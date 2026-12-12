import json
import time
import re
import sys
import asyncio
import subprocess
import httpx
import zipfile
from urllib.parse import quote
import shutil
import datetime
import threading
import traceback
import tempfile
import os
import platform
import requests
import base64
import hashlib
import xml.etree.ElementTree as ET
from pathlib import Path
from functools import wraps
from typing import List, Dict, Optional, Tuple, Set
from dataclasses import dataclass
from uuid import uuid4

# Discord Message Color Constants
DISCORD_BOT_AVAILABLE = True
DISCORD_IMPORT_ERROR: str = ""
DISCORD_COLOR_RED = 0xE74C3C     # Error/Offline
DISCORD_COLOR_GREEN = 0x2ECC71   # Success/Online
DISCORD_COLOR_BLUE = 0x3498DB    # Info/Update
DISCORD_COLOR_ORANGE = 0xE67E22  # Warning/Restart

try:
    import discord
    from discord import app_commands
except ImportError as _discord_err:
    DISCORD_BOT_AVAILABLE = False
    DISCORD_IMPORT_ERROR = str(_discord_err)

from fastapi import FastAPI, Request, Form, BackgroundTasks, WebSocket, WebSocketDisconnect, HTTPException, UploadFile, File
from fastapi.responses import HTMLResponse, RedirectResponse, JSONResponse
from fastapi.staticfiles import StaticFiles
from fastapi.responses import HTMLResponse
from starlette.middleware.sessions import SessionMiddleware
from starlette.templating import Jinja2Templates
from contextlib import asynccontextmanager

# Global Configuration
BASE_DIR = Path(__file__).resolve().parent
CONFIG_FILE = BASE_DIR / "config.json"
APK_DIR = BASE_DIR / "data" / "apks" / "pogo"  # Google/APKM
S_APK_DIR = BASE_DIR / "data" / "apks" / "s-pogo"  # Samsung/APK
EXTRACT_DIR = APK_DIR / "extracted"
POGO_MIRROR_URL = "https://mirror.unownhash.com"
DEFAULT_ARCH = "arm64-v8a"

device_status_cache = {}
update_lock = threading.Lock()
config_lock = threading.RLock()
update_in_progress = False
current_progress = 0

# Helper Functions
def update_progress(progress: int):
    """
    Updates the global progress indicator for UI updates
    
    Args:
        progress: Integer value between 0-100 representing progress percentage
    """
    global current_progress
    current_progress = progress

devices_in_update = {}  # Format: {device_id: {"in_update": True, "update_type": "pogo/mitm/pif", "started_at": timestamp}}
_pogo_installs_running = set()  # Normalized device ids with a PoGo installation currently running
_apk_check_lock = asyncio.Lock()  # Serializes run_apk_check_and_notify() so the APK is only downloaded once
_webhook_recent = {}  # {(title, message): timestamp} used to drop duplicate webhook notifications
# Only meant to catch the same event fired twice by concurrent tasks; it must stay
# short so a legit repeat (device offline -> online -> offline -> online) still goes out
WEBHOOK_DEDUP_SECONDS = 30
device_runtimes = {}
device_setup_tasks = {}  # {setup_id: {device_id, step, step_label, progress, error, needs_auth, completed, results}}

# Logging Helper
_display_name_cache = {}
_display_name_cache_lock = threading.Lock()

def log(message: str, device_id: str = None, category: str = "INFO"):
    """Unified log output with timestamp and device assignment."""
    timestamp = datetime.datetime.now().strftime("%H:%M:%S")

    if device_id:
        device_id = format_device_id(device_id)
        with _display_name_cache_lock:
            cached = _display_name_cache.get(device_id)

        if cached is None:
            # load_config() acquires config_lock - must not be called while
            # holding _display_name_cache_lock, or this can deadlock against
            # save_config() (which holds config_lock while calling
            # clear_display_name_cache(), which needs this same lock).
            config = load_config()
            device = next((d for d in config.get("devices", []) if d["ip"] == device_id), None)
            cached = device.get("display_name") if device else device_id.split(":")[0]
            with _display_name_cache_lock:
                _display_name_cache[device_id] = cached

        tag = cached
    else:
        tag = "--SYSTEM--"

    print(f"[{timestamp}] [{tag}] [{category}] {message}")

def clear_display_name_cache(device_id: str = None):
    """Clear cache when display_name is changed."""
    with _display_name_cache_lock:
        if device_id:
            _display_name_cache.pop(format_device_id(device_id), None)
        else:
            _display_name_cache.clear()

# WebSocket Connection Manager
class ConnectionManager:
    def __init__(self):
        self.active_connections: Set[WebSocket] = set()
        self.max_connections = 50  # Maximum concurrent connections

    async def connect(self, websocket: WebSocket):
        if len(self.active_connections) >= self.max_connections:
            await websocket.close(code=1013, reason="Server overloaded")
            log("Connection rejected: server at maximum capacity", None, "WARNING")
            return
        await websocket.accept()
        self.active_connections.add(websocket)
        log(f"WebSocket client connected ({len(self.active_connections)} active)", None, "API")

    def disconnect(self, websocket: WebSocket):
        self.active_connections.discard(websocket)
        log(f"WebSocket client disconnected ({len(self.active_connections)} active)", None, "API")

    async def broadcast(self, message: dict):
        disconnected_websockets = set()
        for connection in self.active_connections:
            try:
                await connection.send_json(message)
            except Exception:
                disconnected_websockets.add(connection)
        for ws in disconnected_websockets:
            self.active_connections.discard(ws)
        if disconnected_websockets:
            log(f"Removed {len(disconnected_websockets)} disconnected WebSocket(s) ({len(self.active_connections)} remaining)", None, "API")

# Initialize WebSocket manager
ws_manager = ConnectionManager()

# ADB Connection Pool - Optimizes connection management
class ADBConnectionPool:
    """
    Manages ADB connections to devices and minimizes
    reconnection attempts by tracking connection status.
    """
    def __init__(self):
        self.connected_devices = set()
        self.last_command_time = {}  # Track when last command was sent to each device
        self.device_status_cache = {}
        self.update_lock = threading.Lock()
        self.config_lock = threading.RLock()
        self.update_in_progress = False
        self.connection_lock = threading.Lock()
    
    def ensure_connected(self, device_id: str) -> bool:
        """
        Ensures device is connected, but only attempts reconnection
        if necessary to avoid unnecessary ADB commands.
        """
        device_id = format_device_id(device_id)
        
        with self.connection_lock:
            # If we've recently confirmed connection, don't check again
            current_time = time.time()
            if (device_id in self.last_command_time and 
                current_time - self.last_command_time[device_id] < 30):  # 30-second threshold
                return True
                
            # Check if already in connected devices list
            if device_id in self.connected_devices:
                # Verify without reconnect attempt
                devices_result = subprocess.run(
                    ["adb", "devices"],
                    capture_output=True,
                    text=True,
                    timeout=TimeoutConfig.SHORT
                )
                
                device_line_pattern = f"{device_id}\tdevice"
                if device_line_pattern in devices_result.stdout:
                    self.last_command_time[device_id] = current_time
                    return True
                
                # If not found, remove from our tracking set
                self.connected_devices.discard(device_id)
            
            # Connect only if needed
            is_network_device = ":" in device_id
            if is_network_device:
                connect_result = subprocess.run(
                    ["adb", "connect", device_id],
                    timeout=TimeoutConfig.MEDIUM,
                    capture_output=True,
                    text=True
                )
                
                if "connected to" in connect_result.stdout and "already" not in connect_result.stdout:
                    log("Newly connected via ADB", device_id, "INFO")
                
                if "failed" in connect_result.stdout.lower() or "cannot" in connect_result.stdout.lower():
                    return False
            
            # Verify connection
            devices_result = subprocess.run(
                ["adb", "devices"],
                capture_output=True,
                text=True,
                timeout=TimeoutConfig.SHORT
            )
            
            device_line_pattern = f"{device_id}\tdevice"
            if device_line_pattern in devices_result.stdout:
                self.connected_devices.add(device_id)
                self.last_command_time[device_id] = current_time
                return True
            
            return False
    
    def execute_command(self, device_id: str, command: list, timeout: Optional[float] = None) -> subprocess.CompletedProcess:
        """
        Executes an ADB command after ensuring connection,
        updates the last command time for the device.
        timeout defaults to TimeoutConfig.LONG.
        """
        device_id = format_device_id(device_id)
        if self.ensure_connected(device_id):
            # Handle command format with -s parameter
            if command[0] == "adb" and "-s" not in command:
                command.insert(1, "-s")
                command.insert(2, device_id)
                
            result = subprocess.run(
                command, capture_output=True, text=True,
                timeout=timeout if timeout is not None else TimeoutConfig.LONG
            )
            
            with self.connection_lock:
                self.last_command_time[device_id] = time.time()
            
            return result
        else:
            # Simulate a failed command result
            return subprocess.CompletedProcess(
                args=command,
                returncode=1,
                stdout="",
                stderr="Device not connected"
            )
    
    def batch_shell_commands(self, device_id: str, commands: list) -> str:
        """
        Executes multiple shell commands in a single ADB call.
        Returns the combined output.
        """
        device_id = format_device_id(device_id)
        if not self.ensure_connected(device_id):
            return ""
            
        # Join commands with separator and error handling
        script = " && echo '---CMD_SEPARATOR---' && ".join(commands)
        
        # Execute as a single shell command
        cmd = ["adb", "-s", device_id, "shell", script]
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=TimeoutConfig.LONG)
        
        with self.connection_lock:
            self.last_command_time[device_id] = time.time()
            
        if result.returncode == 0:
            return result.stdout
        else:
            log(f"Batch command failed: {result.stderr}", device_id, "ERROR")
            return ""
            
    def cleanup_connections(self):
        """Cleans up stale connections based on last activity time"""
        current_time = time.time()
        with self.connection_lock:
            stale_devices = []
            for device_id in self.connected_devices:
                if (device_id not in self.last_command_time or
                    current_time - self.last_command_time[device_id] > 300):  # 5 minutes
                    stale_devices.append(device_id)
            
            for device_id in stale_devices:
                self.connected_devices.discard(device_id)
                if device_id in self.last_command_time:
                    del self.last_command_time[device_id]

# Create a global instance
adb_pool = ADBConnectionPool()

# Version Manager - Optimizes version checking
class VersionManager:
    """
    Manages device version information with a long-lived cache
    and only fetches versions when actually needed.
    """
    def __init__(self):
        self.version_cache = {}  # Format: {device_id: {"pogo": "0.251.0", "mitm": "1.5.2", "module": "Fork 3.2", "timestamp": 12345678}}
        self.version_lock = threading.Lock()
        self.forced_refresh_device = set()  # Devices that need forced refresh
        
    def mark_for_refresh(self, device_id):
        """Marks a device for refresh at next query"""
        with self.version_lock:
            self.forced_refresh_device.add(device_id)
            
    def clear_refresh_marker(self, device_id):
        """Removes refresh marker for a device"""
        with self.version_lock:
            self.forced_refresh_device.discard(device_id)
    
    def get_version_info(self, device_id, force_refresh=False):
        """
        Gets version information using individual commands,
        with improved timeout handling and caching.
        
        Args:
            device_id: Device identifier
            force_refresh: Whether to ignore cache
            
        Returns:
            dict: Version information or None on error
        """
        device_id = format_device_id(device_id)
        current_time = time.time()
        
        # Check if cache entry exists and is current
        with self.version_lock:
            needs_refresh = (
                force_refresh or
                device_id in self.forced_refresh_device or
                device_id not in self.version_cache or
                current_time - self.version_cache[device_id].get("timestamp", 0) > 86400  # 24-hour cache lifetime
            )
            
            # If device is in update, use cache regardless
            if device_id in devices_in_update and devices_in_update[device_id]["in_update"]:
                needs_refresh = False
                log("In update process, using cached version info", device_id, "VERSION")
            
            # Remove refresh marker if present
            self.forced_refresh_device.discard(device_id)
            
            if not needs_refresh and device_id in self.version_cache:
                return self.version_cache[device_id]
        
        # Initialize version info with defaults
        version_info = {
            "pogo_version": "N/A",
            "mitm_version": "N/A",
            "module_version": "N/A",
            "timestamp": current_time
        }
        
        # Try to get previous values from cache to use as fallback
        previous_info = None
        if device_id in self.version_cache:
            previous_info = self.version_cache[device_id]
        
        success = False
        
        # Use individual commands with shorter timeouts (10 seconds each)
        try:
            # Try PoGo version
            try:
                pogo_package = get_device_package_name(device_id)
                pogo_cmd = f'adb -s {device_id} shell "dumpsys package {pogo_package} | grep versionName"'
                pogo_result = subprocess.run(pogo_cmd, shell=True, capture_output=True, text=True, timeout=TimeoutConfig.MEDIUM)
                if pogo_result.returncode == 0 and pogo_result.stdout:
                    pogo_match = re.search(r'versionName=(\d+\.\d+\.\d+)', pogo_result.stdout)
                    if pogo_match:
                        version_info["pogo_version"] = pogo_match.group(1)
                        log(f"PoGo: {version_info['pogo_version']}", device_id, "VERSION")
                        success = True
            except Exception as e:
                log(f"PoGo version error: {str(e)}", device_id, "ERROR")
            
            # Try MITM version
            try:
                mitm_cmd = f'adb -s {device_id} shell "dumpsys package com.github.furtif.furtifformaps | grep versionName"'
                mitm_result = subprocess.run(mitm_cmd, shell=True, capture_output=True, text=True, timeout=TimeoutConfig.MEDIUM)
                if mitm_result.returncode == 0 and mitm_result.stdout:
                    mitm_match = re.search(r'versionName=(\d+\.\d+(?:\.\d+)?)', mitm_result.stdout)
                    if mitm_match:
                        version_info["mitm_version"] = mitm_match.group(1)
                        log(f"MITM: {version_info['mitm_version']}", device_id, "VERSION")
                        success = True
            except Exception as e:
                log(f"MITM version error: {str(e)}", device_id, "ERROR")
            
            # Try PlayIntegrity module (Fix or Fork, told apart by module.prop)
            for module_id in PIF_MODULE_IDS:
                try:
                    module_cmd = f'adb -s {device_id} shell "su -c \'cat /data/adb/modules/{module_id}/module.prop\'"'
                    module_result = subprocess.run(module_cmd, shell=True, capture_output=True, text=True, timeout=10)
                    module_prop = parse_module_prop(module_result.stdout) if module_result.returncode == 0 else {}
                    if module_prop.get("version"):
                        version_info["module_version"] = f"{module_kind(module_prop)} {module_version_text(module_prop)}"
                        version_info["module_prop"] = module_prop
                        log(f"Module: {version_info['module_version']}", device_id, "VERSION")
                        success = True
                        break
                except Exception as e:
                    log(f"Module version error ({module_id}): {str(e)}", device_id, "ERROR")

            # Update cache if we got at least one value
            if success:
                with self.version_lock:
                    self.version_cache[device_id] = version_info
                log("Version info retrieved", device_id, "VERSION")
                return version_info
                
        except Exception as e:
            log(f"Version check error: {str(e)}", device_id, "ERROR")
        
        # Return cached data if we have it, rather than failing completely
        if previous_info:
            log("Using cached version info as fallback", device_id, "VERSION")
            return previous_info
        
        # If all else fails
        log("No version information available", device_id, "VERSION")
        return version_info

    def get_devices_needing_pogo_update(self, latest_version):
        """
        Finds Google devices needing a PoGo update (the auto-update only has Google APKs)
        
        Args:
            latest_version: The latest available Google PoGo version
            
        Returns:
            list: List of device IDs needing update
        """
        config = load_config()
        devices_to_update = []
        
        for device in config.get("devices", []):
            device_id = device["ip"]
            
            if pogo_type_of_device(device) != "google":
                log("Samsung PoGo, skipping Google auto-update", device_id, "UPDATE")
                continue
            
            # Check ADB connection only once per device
            connected, error = check_adb_connection(device_id)
            if not connected:
                log(f"ADB not reachable, skipping update check: {error}", device_id, "UPDATE")
                continue
                
            # Get version info from cache (no force refresh)
            version_info = self.get_version_info(device_id, force_refresh=False)
            
            if not version_info:
                log("No version information available", device_id, "VERSION")
                continue
                
            installed_version = version_info.get("pogo_version", "N/A")
            
            # Compare versions
            if installed_version == "N/A":
                log("Unknown PoGo version, will update", device_id, "UPDATE")
                devices_to_update.append(device_id)
            elif installed_version != latest_version:
                log(f"Needs update from {installed_version} to {latest_version}", device_id, "UPDATE")
                devices_to_update.append(device_id)
            else:
                log(f"Already has latest version {latest_version}, skipping", device_id, "UPDATE")
                
        return devices_to_update
    
# Global instance
version_manager = VersionManager()

# Configuration Management
def save_config(config):
    """
    Saves the configuration to config.json.
    Creates a backup before writing. Uses atomic write (temp file + rename)
    to prevent data loss on crash.
    """
    with config_lock:
        try:
            # Create backup if config file exists
            if CONFIG_FILE.exists():
                backup_file = CONFIG_FILE.with_suffix('.json.bak')
                try:
                    shutil.copy2(CONFIG_FILE, backup_file)
                except Exception as e:
                    log(f"Warning: Could not create config backup: {e}", None, "CONFIG")

            # Atomic write: write to temp file first, then rename
            config_dir = CONFIG_FILE.parent
            tmp_fd, tmp_path = tempfile.mkstemp(dir=str(config_dir), suffix='.json.tmp')
            try:
                with os.fdopen(tmp_fd, "w", encoding="utf-8") as f:
                    json.dump(config, f, indent=4, ensure_ascii=False)
                    f.flush()
                    os.fsync(f.fileno())
                try:
                    os.replace(tmp_path, str(CONFIG_FILE))
                except OSError:
                    # Fallback for Docker bind-mounts or locked files
                    # where os.replace() fails with "Device or resource busy"
                    shutil.copy2(tmp_path, str(CONFIG_FILE))
                    os.unlink(tmp_path)
            except Exception:
                if os.path.exists(tmp_path):
                    os.unlink(tmp_path)
                raise

        except Exception as e:
            log(f"Error saving config: {e}", None, "ERROR")
            # Try to restore from backup
            backup_file = CONFIG_FILE.with_suffix('.json.bak')
            if backup_file.exists():
                log("Attempting to restore config from backup", None, "CONFIG")
                try:
                    shutil.copy2(backup_file, CONFIG_FILE)
                    log("Config restored from backup", None, "CONFIG")
                except Exception as restore_error:
                    log(f"Failed to restore config: {restore_error}", None, "ERROR")
            return

    # Clear display name cache when config changes. This must happen after
    # config_lock is released above - it acquires _display_name_cache_lock,
    # and doing that while still holding config_lock could deadlock against
    # log() (which holds _display_name_cache_lock while calling
    # load_config(), which needs config_lock).
    clear_display_name_cache()

def load_config():
    """
    Loads the configuration from config.json.
    If the file doesn't exist, creates it with default values.
    On read errors, attempts to load from backup before falling back to defaults.
    """
    default_config = {
        "devices": [],
        "users": [],
        "discord_webhook_url": "",
        "vps_mode": "auto",
        "pif_auto_update_enabled": True,
        "pogo_auto_update_enabled": True,
        "pif_module_sources": [
            {
                "name": "PlayIntegrityFork (Official)",
                "repo": "osm0sis/PlayIntegrityFork",
                "enabled": True,
                "is_default": True
            }
        ],
        "pogo_sources": [
            {
                "name": "UnownHash Mirror",
                "type": "mirror",
                "url": POGO_MIRROR_URL,
                "enabled": True,
                "is_default": True
            }
        ]
    }

    with config_lock:
        if not CONFIG_FILE.exists():
            log(f"Config file not found, creating default config", None, "CONFIG")
            save_config(default_config)
            return default_config

        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                config = json.load(f)
        except (json.JSONDecodeError, IOError) as e:
            log(f"Error reading config file: {e}", None, "ERROR")
            # Try backup before falling back to defaults
            backup_file = CONFIG_FILE.with_suffix('.json.bak')
            if backup_file.exists():
                try:
                    log("Attempting to load config from backup", None, "CONFIG")
                    with open(backup_file, "r", encoding="utf-8") as f:
                        config = json.load(f)
                    log("Config loaded from backup successfully", None, "CONFIG")
                    save_config(config)  # Restore backup as active config
                except (json.JSONDecodeError, IOError) as backup_error:
                    log(f"Backup also corrupted: {backup_error}, creating default config", None, "ERROR")
                    save_config(default_config)
                    return default_config
            else:
                log("No backup available, creating default config", None, "ERROR")
                save_config(default_config)
                return default_config

        # Ensure all required fields exist
        for device in config.get("devices", []):
            device.setdefault("display_name", device["ip"].split(":")[0])
            device.setdefault("pogo_version", "N/A")
            device.setdefault("mitm_version", "N/A")
            device.setdefault("module_version", "N/A")
            device.setdefault("control_enabled", False)
            device.setdefault("memory_threshold", 200)
        config.setdefault("devices", [])
        config.setdefault("users", [])
        config.setdefault("discord_webhook_url", "")
        config.setdefault("pif_auto_update_enabled", True)
        config.setdefault("pogo_auto_update_enabled", True)
        config.setdefault("device_token", "")
        config.setdefault("vps_mode", "auto")
        config.setdefault("discord_bot_token", "")
        config.setdefault("discord_bot_channel_id", "")
        config.setdefault("discord_bot_role_id", "")
        config.setdefault("discord_bot_notify_channel_id", "")
        config.setdefault("pif_module_sources", [
            {
                "name": "PlayIntegrityFork (Official)",
                "repo": "osm0sis/PlayIntegrityFork",
                "enabled": True,
                "is_default": True
            }
        ])
        config.setdefault("pogo_sources", [
            {
                "name": "UnownHash Mirror",
                "type": "mirror",
                "url": POGO_MIRROR_URL,
                "enabled": True,
                "is_default": True
            }
        ])
        return config

def needs_setup() -> bool:
    """Check if initial setup is needed (no users configured)."""
    config = load_config()
    return len(config.get("users", [])) == 0

def update_device_info(ip: str, details: dict, furtif_config: dict = None):
    """
    Updates device information in config.json.
    
    Args:
        ip: Device IP address
        details: Device details (display_name, versions)
        furtif_config: Optional Furtif/Map World config settings
    """
    config = load_config()
    for device in config["devices"]:
        if device["ip"] == ip:
            device.update({
                "display_name": details["display_name"],
                "pogo_version": details.get("pogo_version", "N/A"),
                "mitm_version": details.get("mitm_version", "N/A"),
                "module_version": details.get("module_version", "N/A")
            })
            # Save Furtif config if provided
            if furtif_config:
                device["furtif_config"] = furtif_config
    save_config(config)

# Caching Mechanism
def ttl_cache(ttl: int):
    def decorator(func):
        cache = {}
        @wraps(func)
        def wrapper(*args, **kwargs):
            key = (args, tuple(sorted(kwargs.items())))
            now = time.time()
            if key in cache:
                result, timestamp = cache[key]
                if now - timestamp < ttl:
                    return result
            result = func(*args, **kwargs)
            cache[key] = (result, now)
            return result
        def cache_clear():
            cache.clear()
        wrapper.cache_clear = cache_clear
        return wrapper
    return decorator

# Discord Webhook Notification Function
async def send_discord_webhook(message: str, title: str = None, color: int = DISCORD_COLOR_BLUE):
    """Sends a notification via Discord webhook URL."""
    cfg = load_config()
    webhook_url = cfg.get("discord_webhook_url", "").strip()
    if not webhook_url:
        return False
    # Drop an identical notification already sent within the dedup window
    now = time.time()
    for key, ts in list(_webhook_recent.items()):
        if now - ts > WEBHOOK_DEDUP_SECONDS:
            del _webhook_recent[key]
    dedup_key = (title or "", message)
    if dedup_key in _webhook_recent:
        log(f"Discord webhook duplicate suppressed: {message}", None, "API")
        return False
    _webhook_recent[dedup_key] = now
    try:
        embed = {
            "title": title or "Rotomina Notification",
            "description": message,
            "color": color,
            "timestamp": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "footer": {"text": "Rotomina"}
        }
        payload = {"embeds": [embed]}
        response = requests.post(webhook_url, json=payload, timeout=10)
        if response.status_code in (200, 204):
            log(f"Discord webhook sent: {message}", None, "API")
            return True
        else:
            log(f"Discord webhook error: HTTP {response.status_code}", None, "ERROR")
            return False
    except Exception as e:
        log(f"Discord webhook error: {e}", None, "ERROR")
        return False


# Discord Notification Function (via Bot or Webhook)
async def send_discord_notification(message: str, title: str = None, color: int = DISCORD_COLOR_BLUE):
    """Sends a notification via Discord webhook (if configured) or bot."""
    cfg = load_config()
    # Try webhook first if configured
    webhook_url = cfg.get("discord_webhook_url", "").strip()
    if webhook_url:
        return await send_discord_webhook(message, title, color)
    # Fallback to bot if available
    if not DISCORD_BOT_AVAILABLE or _discord_bot_client is None:
        return False
    channel_id = cfg.get("discord_bot_notify_channel_id", "").strip()
    if not channel_id:
        return False
    try:
        channel = _discord_bot_client.get_channel(int(channel_id))
        if channel is None:
            log(f"Discord notify channel {channel_id} not found", None, "ERROR")
            return False
        embed = discord.Embed(
            title=title or "Rotomina Notification",
            description=message,
            color=color,
            timestamp=datetime.datetime.now(datetime.timezone.utc),
        )
        embed.set_footer(text="Rotomina")
        await channel.send(embed=embed)
        log(f"Discord notification sent: {message}", None, "API")
        return True
    except Exception as e:
        log(f"Discord notification error: {e}", None, "ERROR")
        return False


# ─────────────────────────── Discord Bot ───────────────────────────

_discord_bot_client: "discord.Client | None" = None
_discord_status_message_id: "int | None" = None
_discord_recent_events: list = []  # List of (timestamp, message) tuples, max 10


def add_discord_event(message: str):
    """Add an event to the recent events list for the live status embed."""
    _discord_recent_events.insert(0, (time.time(), message))
    del _discord_recent_events[10:]  # Keep last 10


def _format_relative_time(ts: float) -> str:
    """Format a timestamp as relative time (e.g. '2 min ago')."""
    diff = int(time.time() - ts)
    if diff < 60:
        return "just now"
    elif diff < 3600:
        m = diff // 60
        return f"{m} min ago"
    elif diff < 86400:
        h = diff // 3600
        return f"{h}h ago"
    else:
        d = diff // 86400
        return f"{d}d ago"


async def start_discord_bot():
    """Start the Discord bot if a token is configured. Runs as a background task."""
    global _discord_bot_client

    if not DISCORD_BOT_AVAILABLE:
        log("discord.py not installed – bot disabled. Run: pip install discord.py>=2.3.0", None, "DISCORD")
        return

    config = load_config()
    token = config.get("discord_bot_token", "").strip()
    if not token:
        return

    intents = discord.Intents.default()
    client = discord.Client(intents=intents)
    tree = app_commands.CommandTree(client)
    _discord_bot_client = client

    def _check_permissions(interaction: discord.Interaction) -> bool:
        """Returns True if the interaction satisfies the configured channel/role restrictions."""
        cfg = load_config()
        allowed_channel = cfg.get("discord_bot_channel_id", "").strip()
        allowed_role = cfg.get("discord_bot_role_id", "").strip()
        if allowed_channel and str(interaction.channel_id) != allowed_channel:
            return False
        if allowed_role:
            role_ids = [str(r.id) for r in getattr(interaction.user, "roles", [])]
            if allowed_role not in role_ids:
                return False
        return True

    @tree.command(name="update_pogo", description="Update PoGo on all Google devices")
    async def _cmd_update_pogo(interaction: discord.Interaction):
        if not _check_permissions(interaction):
            await interaction.response.send_message("Not authorized.", ephemeral=True)
            return
        if update_in_progress:
            await interaction.response.send_message("An update is already in progress.", ephemeral=True)
            return
        await interaction.response.send_message("⏳ Starting PoGo update…")

        async def _run():
            try:
                cfg = load_config()
                device_ips = [d["ip"] for d in cfg.get("devices", []) if pogo_type_of_device(d) == "google"]
                versions = get_available_versions("google")
                if not versions.get("latest"):
                    await interaction.followup.send("❌ Error: No versions available.")
                    return
                entry = versions["latest"]
                apk_file = APK_DIR / entry["filename"]
                if not apk_file.exists():
                    apk_file = download_apk(entry)
                extract_dir = EXTRACT_DIR / entry["version"]
                unzip_apk(apk_file, extract_dir)
                await perform_installations(device_ips, extract_dir)
                await interaction.followup.send(
                    f"✅ PoGo {entry['version']} installed on {len(device_ips)} device(s)."
                )
            except Exception as e:
                await interaction.followup.send(f"❌ Update failed: {e}")

        asyncio.create_task(_run())

    @tree.command(name="restart", description="Restart PoGo/MITM on all devices")
    async def _cmd_restart(interaction: discord.Interaction):
        if not _check_permissions(interaction):
            await interaction.response.send_message("Not authorized.", ephemeral=True)
            return
        await interaction.response.send_message("⏳ Initiating restart…")

        async def _run():
            try:
                cfg = load_config()
                devices = cfg.get("devices", [])
                for dev in devices:
                    ip = dev["ip"]
                    control_enabled = dev.get("control_enabled", False)
                    name = dev.get("display_name") or ip.split(":")[0]
                    if await optimized_app_start(ip, control_enabled):
                        await notify_apps_restarted(name, ip, "/restart command on Discord")
                        asyncio.create_task(watch_back_online(ip, name))
                    else:
                        await notify_apps_restart_failed(name, ip, "/restart command on Discord")
                await interaction.followup.send(f"✅ Restart triggered on {len(devices)} device(s).")
            except Exception as e:
                await interaction.followup.send(f"❌ Restart failed: {e}")

        asyncio.create_task(_run())

    @client.event
    async def on_ready():
        await tree.sync()
        log(f"Discord Bot logged in as {client.user}", None, "DISCORD")
        await update_discord_status_embed()

    try:
        await client.start(token)
    except discord.LoginFailure:
        log("Discord Bot: Invalid token – bot not started.", None, "DISCORD")
    except Exception as e:
        log(f"Discord Bot error: {e}", None, "DISCORD")
    finally:
        try:
            await client.close()
        except Exception:
            pass
        # Clear global reference when bot disconnects
        if _discord_bot_client is client:
            _discord_bot_client = None


# ────────────────────────────────────────────────────────────────────

# Centralized timeout configuration
class TimeoutConfig:
    SHORT = 5      # Quick operations (disconnect, simple checks)  
    MEDIUM = 10    # Standard operations (connect, version checks)
    LONG = 30      # Complex operations (installations, downloads)
    HTTP = 15      # HTTP requests
    ADB_KEYGEN = 10 # ADB key generation

# ── Live Status Embed ──

async def update_discord_status_embed():
    """Update or create the persistent status embed in the notification channel."""
    global _discord_status_message_id
    if not DISCORD_BOT_AVAILABLE or _discord_bot_client is None:
        return
    if not _discord_bot_client.is_ready():
        return

    cfg = load_config()
    channel_id = cfg.get("discord_bot_notify_channel_id", "").strip()
    if not channel_id:
        return

    try:
        channel = _discord_bot_client.get_channel(int(channel_id))
        if channel is None:
            return

        # Build embed
        data = await get_status_data()
        devices = data.get("devices", [])
        online = sum(1 for d in devices if d.get("is_alive"))
        total = len(devices)

        if online == total:
            color = DISCORD_COLOR_GREEN
        elif online == 0:
            color = DISCORD_COLOR_RED
        else:
            color = DISCORD_COLOR_ORANGE

        summary_icon = "✅" if online == total else ("🔴" if online == 0 else "⚠️")
        lines = [f"**{summary_icon} {online}/{total} Devices Online**\n"]

        for dev in devices:
            alive = "🟢" if dev.get("is_alive") else "🔴"
            adb = "✅" if dev.get("status") else "❌"
            in_upd = " ⏳" if dev.get("in_update") else ""
            name = dev.get("display_name") or dev.get("ip", "?")
            pogo_ver = dev.get("pogo", "N/A")
            mitm_ver = dev.get("mitm", "N/A")
            lines.append(f"{alive} **{name}**{in_upd}")
            lines.append(f"ADB {adb} · PoGo `{pogo_ver}` · MITM `{mitm_ver}`\n")

        # Recent events section
        if _discord_recent_events:
            lines.append("📋 **Recent Events**")
            for ts, event_msg in _discord_recent_events[:10]:
                rel = _format_relative_time(ts)
                lines.append(f"• {event_msg} ({rel})")

        embed = discord.Embed(
            title="Rotomina – Device Status",
            description="\n".join(lines),
            color=color,
            timestamp=datetime.datetime.now(datetime.timezone.utc),
        )
        embed.set_footer(text="Rotomina · Live Status")

        # Try to edit existing message
        msg_id = _discord_status_message_id or cfg.get("discord_status_message_id")
        if msg_id:
            try:
                msg = await channel.fetch_message(int(msg_id))
                await msg.edit(embed=embed)
                return
            except (discord.NotFound, discord.HTTPException):
                pass  # Message deleted → send new one

        # Send new message and persist ID
        msg = await channel.send(embed=embed)
        _discord_status_message_id = msg.id
        cfg["discord_status_message_id"] = msg.id
        save_config(cfg)
    except Exception as e:
        log(f"Discord status embed error: {e}", None, "ERROR")


# Helper functions that add events and trigger embed update
async def notify_device_offline(device_name: str, ip: str):
    add_discord_event(f"{device_name} went offline")
    await update_discord_status_embed()
    await send_discord_webhook(f"Device {device_name} ({ip}) went offline", "Device Offline", DISCORD_COLOR_RED)

async def notify_device_online(device_name: str, ip: str):
    add_discord_event(f"{device_name} is back online")
    await update_discord_status_embed()
    await send_discord_webhook(f"Device {device_name} ({ip}) is back online", "Device Online", DISCORD_COLOR_GREEN)

async def notify_memory_restart(device_name: str, ip: str, memory: int, threshold: int):
    add_discord_event(f"{device_name} restarted — low memory")
    await update_discord_status_embed()
    await send_discord_webhook(f"Device {device_name} restarted due to low memory ({memory}MB < {threshold}MB)", "Memory Restart", DISCORD_COLOR_ORANGE)

async def notify_update_installed(device_name: str, ip: str, update_type: str, version: str):
    add_discord_event(f"{update_type} {version} installed on {device_name}")
    await update_discord_status_embed()
    await send_discord_webhook(f"{update_type} {version} installed on {device_name}", "Update Installed", DISCORD_COLOR_GREEN)

async def notify_update_downloaded(update_type: str, version: str):
    add_discord_event(f"{update_type} {version} downloaded")
    await update_discord_status_embed()
    await send_discord_webhook(f"{update_type} {version} downloaded and ready for installation", "Update Downloaded", DISCORD_COLOR_BLUE)

_rotomina_started_at = time.time()

async def notify_rotomina_started():
    devices = load_config().get("devices", [])
    add_discord_event("Rotomina started")
    await send_discord_webhook(f"Rotomina started, monitoring {len(devices)} device(s)",
                               "Rotomina Started", DISCORD_COLOR_GREEN)

async def notify_rotomina_stopped():
    uptime = format_runtime(time.time() - _rotomina_started_at)
    await send_discord_webhook(f"Rotomina stopped after {uptime} of uptime, devices are no longer monitored",
                               "Rotomina Stopped", DISCORD_COLOR_RED)

_back_online_watchers = set()  # device ids with a watch_back_online() task running

async def watch_back_online(device_id: str, device_name: str, timeout: int = 300):
    """
    After a manual restart or a PoGo update, sends "Device Online" once the Rotom API reports the
    device alive again. The device drops for a few seconds while restarting, which
    the status loop's 60s grace period hides, so the monitor never sees an
    offline -> online change and would never announce it.
    """
    device_id = format_device_id(device_id)
    if device_id in _back_online_watchers:
        return
    _back_online_watchers.add(device_id)
    started = time.time()
    saw_drop = False
    try:
        while time.time() - started < timeout:
            await asyncio.sleep(5)
            status = device_status_cache.get(device_id) or {}
            if status.get("offline_announced"):
                # An offline was announced: the monitor sends the matching online itself
                return
            if status.get("last_online_notification", 0) > started:
                # The monitor already announced "online" meanwhile (e.g. its first check
                # after Rotomina started): do not send it a second time
                log("Online already announced by the monitor - watcher stopped", device_id, "MONITOR")
                return
            if not status.get("api_alive", status.get("is_alive", False)):
                saw_drop = True
                continue
            # Alive: after a drop seen here, a drop seen between two of our checks,
            # or (if the restart was too quick for the API to ever report it) 90s
            if saw_drop or status.get("api_alive_changed", 0) > started or time.time() - started >= 90:
                log("Back online after restart - notification sent", device_id, "MONITOR")
                await notify_device_online(device_name, device_id)
                # Let the status monitor know, so it does not announce the same "online" again
                status = device_status_cache.setdefault(device_id, {})
                status["last_online_notification"] = time.time()
                status["offline_announced"] = False
                return
        log(f"Not back online {timeout}s after restart", device_id, "MONITOR")
        await notify_event(f"{device_name} not back online after restart",
                           f"Device {device_name} ({device_id}) is not back online {timeout // 60} min after the restart",
                           "Not Back Online", DISCORD_COLOR_RED)
    finally:
        _back_online_watchers.discard(device_id)

async def notify_event(event_msg: str, webhook_msg: str, title: str, color: int = DISCORD_COLOR_BLUE):
    """Adds an event to the live status embed and sends it to the webhook."""
    add_discord_event(event_msg)
    await update_discord_status_embed()
    await send_discord_webhook(webhook_msg, title, color)

def _device_name(device_ip: str) -> str:
    """Display name of a device, falling back to its IP."""
    try:
        return get_device_details(device_ip).get("display_name") or device_ip.split(":")[0]
    except Exception:
        return device_ip.split(":")[0]

async def notify_apps_restarted(device_name: str, ip: str, reason: str):
    await notify_event(f"{device_name} apps restarted — {reason}",
                       f"Apps restarted on {device_name} ({ip}): {reason}",
                       "Apps Restarted", DISCORD_COLOR_ORANGE)

async def notify_apps_restart_failed(device_name: str, ip: str, reason: str):
    await notify_event(f"{device_name} apps restart failed",
                       f"Failed to restart apps on {device_name} ({ip}): {reason}",
                       "Restart Failed", DISCORD_COLOR_RED)

async def notify_device_reboot(device_name: str, ip: str, reason: str):
    await notify_event(f"{device_name} rebooting — {reason}",
                       f"Device {device_name} ({ip}) is rebooting: {reason}",
                       "Device Reboot", DISCORD_COLOR_ORANGE)

async def notify_update_failed(device_name: str, ip: str, update_type: str, reason: str):
    await notify_event(f"{update_type} update failed on {device_name}",
                       f"{update_type} update failed on {device_name} ({ip}): {reason}",
                       "Update Failed", DISCORD_COLOR_RED)


# ─────────────────────────── VPS Server Selection ───────────────────────────
# Every request to the Protomines backend (token validation, MapWorld download)
# goes through vps_call()/vps_request(), which pick the server from the
# "vps_mode" setting: auto (Main first, Rescue as fallback), main or rescue.

VPS_SERVERS = {
    "main": {"name": "Main VPS", "host": "protomines.ddns.net"},
    "rescue": {"name": "Rescue VPS", "host": "protomines.zapto.org"},
}
VPS_MODES = ("auto", "main", "rescue")
VPS_TOKEN_PATH = "/api/access/get_access_status.php"
VPS_MAPWORLD_PATH = "/apk/MapWorld-release.zip"
VPS_CONNECT_TIMEOUT = 5       # seconds; a blocked server usually drops packets silently
VPS_PROBE_TIMEOUT = 8         # seconds for one health check request
VPS_CHECK_INTERVAL = 60       # seconds between two health checks
VPS_FAILBACK_SUCCESSES = 3    # consecutive good checks of Main before returning to it
VPS_FAILBACK_COOLDOWN = 600   # minimum seconds on Rescue before returning to Main


class VPSUnavailable(Exception):
    """The server answered, but not with the Protomines service (block page, 403, 5xx...)."""
    def __init__(self, message: str, response: Optional[httpx.Response] = None):
        super().__init__(message)
        self.response = response


def _ensure_vps_response(response: httpx.Response, expect: str) -> None:
    """
    Raises VPSUnavailable when the response does not come from a working service.
    expect: "api" (JSON object with a "success" field) or "file" (a download).

    A blocked country does not always get a 403: the packets can be dropped
    (timeout), the connection reset, or the request redirected to a block page.
    So for the API only its own JSON counts as an answer, whatever the status:
    it refuses an invalid token with a 403 + JSON, which must not switch server.
    A file must come with 200 and not be a web page.
    """
    status = response.status_code
    if expect == "api":
        try:
            body = response.json()
        except ValueError:
            body = None
        if not isinstance(body, dict) or "success" not in body:
            raise VPSUnavailable(f"HTTP {status}, not the Protomines API", response)
    elif status != 200:
        raise VPSUnavailable(f"HTTP {status}", response)
    elif "text/html" in response.headers.get("content-type", "").lower():
        raise VPSUnavailable("HTML page received instead of the file", response)


class VPSManager:
    """Tracks the health of both servers and decides which one is active."""

    def __init__(self):
        self.health = {
            key: {"online": None, "error": "", "last_check": None, "successes": 0}
            for key in VPS_SERVERS
        }
        self._auto_active = "main"
        self._switched_at = 0.0       # time.monotonic() of the last automatic switch
        self.fallback_since = None    # unix time, for the UI
        self.fallback_reason = ""
        self._check_lock = asyncio.Lock()

    @property
    def mode(self) -> str:
        mode = load_config().get("vps_mode", "auto")
        return mode if mode in VPS_MODES else "auto"

    @property
    def active(self) -> str:
        mode = self.mode
        return self._auto_active if mode == "auto" else mode

    def candidates(self) -> List[str]:
        """Servers to try for a request, in order. Only Auto has a second one."""
        mode = self.mode
        if mode != "auto":
            return [mode]
        return [self._auto_active] + [key for key in VPS_SERVERS if key != self._auto_active]

    def set_mode(self, mode: str) -> None:
        """Saves the mode; the next request already uses it."""
        config = load_config()
        config["vps_mode"] = mode
        save_config(config)
        # Auto starts again from Main, unless it is already known to be down
        self._auto_active = "main"
        self.fallback_since = None
        self.fallback_reason = ""
        if mode == "auto":
            self._evaluate()
        # A validation result obtained from the previous server must not be reused
        _token_validation_cache.clear()
        log(f"VPS mode set to '{mode}', active server: {VPS_SERVERS[self.active]['host']}", None, "CONFIG")

    def record(self, key: str, online: bool, error: str = "", probe: bool = False) -> None:
        """Stores a health result, from a periodic check or from a real request."""
        state = self.health[key]
        if state["online"] != online:
            log(f"{VPS_SERVERS[key]['name']} is {'online' if online else f'offline: {error}'}",
                None, "INFO" if online else "WARNING")
        state["online"] = online
        state["error"] = "" if online else error
        state["last_check"] = time.time()
        if not online:
            state["successes"] = 0
        elif probe:
            state["successes"] += 1

    def switch_to(self, key: str, reason: str) -> None:
        """Changes the active server of the Auto mode."""
        if self.mode != "auto" or self._auto_active == key:
            return
        self._auto_active = key
        self._switched_at = time.monotonic()
        if key == "rescue":
            self.fallback_since = time.time()
            self.fallback_reason = reason
        else:
            self.fallback_since = None
            self.fallback_reason = ""
        log(f"VPS auto mode switched to {VPS_SERVERS[key]['name']}: {reason}", None, "WARNING")

    def _evaluate(self) -> None:
        """Applies the Auto rules to the last known health of both servers."""
        main, rescue = self.health["main"], self.health["rescue"]
        if self._auto_active == "main":
            if main["online"] is False and rescue["online"]:
                self.switch_to("rescue", f"Main unavailable ({main['error']})")
        elif main["online"]:
            if rescue["online"] is False:
                self.switch_to("main", "Rescue unavailable, Main online")
            elif (main["successes"] >= VPS_FAILBACK_SUCCESSES
                    and time.monotonic() - self._switched_at >= VPS_FAILBACK_COOLDOWN):
                self.switch_to("main", "Main is stable again")

    async def _probe(self, key: str) -> Tuple[bool, str]:
        """
        Checks that the API really answers, not just DNS or the TCP port. A GET
        without token gets a small JSON refusal. One retry, so that a single
        lost packet does not count as an outage.
        """
        error = ""
        for attempt in range(2):
            if attempt:
                await asyncio.sleep(2)
            try:
                async with httpx.AsyncClient() as client:
                    response = await client.get(
                        f"https://{VPS_SERVERS[key]['host']}{VPS_TOKEN_PATH}",
                        timeout=httpx.Timeout(VPS_PROBE_TIMEOUT, connect=VPS_CONNECT_TIMEOUT)
                    )
                _ensure_vps_response(response, "api")
                return True, ""
            except Exception as e:
                error = str(e) or type(e).__name__
        return False, error

    async def check(self) -> None:
        """Checks both servers (also in manual mode, for the Settings page)."""
        async with self._check_lock:
            keys = list(VPS_SERVERS)
            results = await asyncio.gather(*(self._probe(key) for key in keys))
            for key, (online, error) in zip(keys, results):
                self.record(key, online, error, probe=True)
            if self.mode == "auto":
                self._evaluate()

    def status(self) -> dict:
        """State shown in the Settings page."""
        mode, active = self.mode, self.active
        fallback = mode == "auto" and active == "rescue"
        return {
            "mode": mode,
            "active": active,
            "active_host": VPS_SERVERS[active]["host"],
            "fallback": fallback,
            "fallback_since": self.fallback_since if fallback else None,
            "fallback_reason": self.fallback_reason if fallback else "",
            "servers": {
                key: {
                    **server,
                    "online": self.health[key]["online"],
                    "error": self.health[key]["error"],
                    "last_check": self.health[key]["last_check"],
                }
                for key, server in VPS_SERVERS.items()
            },
        }


vps_manager = VPSManager()


def get_active_vps() -> str:
    """Host name of the server currently in use."""
    return VPS_SERVERS[vps_manager.active]["host"]


async def vps_call(operation):
    """
    Runs `await operation(base_url)` against the active server. In Auto mode, if
    that server is unavailable, runs it once more against the other one and, when
    that works, makes it the active server. Never tries more than two servers;
    the last error is raised when none works.
    """
    last_error = None
    for key in vps_manager.candidates():
        try:
            result = await operation(f"https://{VPS_SERVERS[key]['host']}")
        except (httpx.RequestError, VPSUnavailable) as e:
            error = str(e) or type(e).__name__
            vps_manager.record(key, False, error)
            log(f"Request to {VPS_SERVERS[key]['name']} failed: {error}", None, "WARNING")
            last_error = e
            continue
        vps_manager.record(key, True)
        if last_error is not None:
            vps_manager.switch_to(key, f"Request failed ({str(last_error) or type(last_error).__name__})")
        return result
    raise last_error


async def vps_request(method: str, path: str, expect: str, timeout: float, **kwargs) -> httpx.Response:
    """Sends one request to the active server, with the fallback of vps_call()."""
    async def operation(base_url: str) -> httpx.Response:
        async with httpx.AsyncClient() as client:
            response = await client.request(
                method, base_url + path,
                timeout=httpx.Timeout(timeout, connect=VPS_CONNECT_TIMEOUT), **kwargs
            )
        _ensure_vps_response(response, expect)
        return response

    try:
        return await vps_call(operation)
    except VPSUnavailable as e:
        # Plain HTTP errors are handled by the callers, which check the status code
        if e.response is not None and e.response.status_code != 200:
            return e.response
        raise


# Device token status on each server, for the Settings page. Every validation is
# logged by the server (Discord message, updated_at), so it is only done when the
# page asks for it and kept VPS_TOKEN_STATUS_TTL seconds.
VPS_TOKEN_STATUS_TTL = 300
_vps_token_status: Dict[str, object] = {"token": None, "checked_at": 0.0, "servers": {}}


async def check_token_on_server(key: str, token: str) -> dict:
    """Validates the token on one given server, without fallback, cache or saving anything."""
    try:
        async with httpx.AsyncClient() as client:
            response = await client.post(
                f"https://{VPS_SERVERS[key]['host']}{VPS_TOKEN_PATH}",
                json={"encoded_token": token},
                timeout=httpx.Timeout(15, connect=VPS_CONNECT_TIMEOUT)
            )
        _ensure_vps_response(response, "api")
        body = response.json()
        return {"state": "valid" if body.get("success") else "invalid", "message": str(body.get("message", ""))}
    except (httpx.RequestError, VPSUnavailable) as e:
        return {"state": "unreachable", "message": str(e) or type(e).__name__}


async def get_vps_token_status(refresh: bool = False) -> dict:
    """Token status on both servers, from the cache unless it is older than the TTL or refresh is asked."""
    token = load_config().get("device_token", "").strip()
    if not token:
        return {"checked_at": None, "servers": {key: {"state": "not_set", "message": ""} for key in VPS_SERVERS}}
    token_id = hashlib.sha256(token.encode()).hexdigest()
    cache = _vps_token_status
    if refresh or cache["token"] != token_id or time.time() - cache["checked_at"] > VPS_TOKEN_STATUS_TTL:
        keys = list(VPS_SERVERS)
        results = await asyncio.gather(*(check_token_on_server(key, token) for key in keys))
        cache.update(token=token_id, checked_at=time.time(), servers=dict(zip(keys, results)))
    return {"checked_at": cache["checked_at"], "servers": cache["servers"]}


async def vps_monitor_task():
    """Periodically checks both servers, to detect outages and the return of Main."""
    while True:
        try:
            await vps_manager.check()
        except Exception as e:
            log(f"VPS check error: {e}", None, "ERROR")
        await asyncio.sleep(VPS_CHECK_INTERVAL)


# Token Validation Functions

# Cache for token validation results: {token_hash: (is_valid, message, timestamp)}
_token_validation_cache: Dict[str, Tuple[bool, str, float]] = {}
TOKEN_CACHE_TTL = 300  # 5 minutes

async def validate_device_token(token: str, bypass_cache: bool = False) -> Tuple[bool, str]:
    """
    Validates a device token against the Protomines API.
    Results are cached for 5 minutes to reduce API calls.
    Retries up to 3 times on server errors (HTTP 5xx).

    Args:
        token: The encoded token to validate
        bypass_cache: If True, skip the cache and force a fresh API call

    Returns:
        Tuple[bool, str]: (is_valid, message)
        - is_valid: True if token is valid and has access
        - message: API response message
    """
    if not token or not token.strip():
        return (False, "No token provided")

    token_stripped = token.strip()

    # Check cache first (unless bypassed)
    if not bypass_cache and token_stripped in _token_validation_cache:
        cached_valid, cached_msg, cached_time = _token_validation_cache[token_stripped]
        if time.time() - cached_time < TOKEN_CACHE_TTL:
            log(f"Token validation from cache: valid={cached_valid}", None, "CONFIG")
            return (cached_valid, cached_msg)

    max_retries = 3
    for attempt in range(max_retries):
        try:
            # Server chosen by the VPS selection, with automatic fallback in Auto mode
            response = await vps_request(
                "POST", VPS_TOKEN_PATH, expect="api", timeout=15,
                json={"encoded_token": token_stripped}
            )

            if response.status_code >= 500 and attempt < max_retries - 1:
                wait_time = 2 ** attempt  # 1s, 2s
                log(f"Token validation API returned {response.status_code}, retrying in {wait_time}s (attempt {attempt + 1}/{max_retries})", None, "WARN")
                await asyncio.sleep(wait_time)
                continue

            if response.status_code != 200:
                log(f"Token validation API returned status {response.status_code}", None, "ERROR")
                return (False, f"API error: HTTP {response.status_code}")

            result = response.json()

            success = result.get("success", False)
            message = result.get("message", "Unknown response")
            # Optional: If the API returns specific access levels or device tokens, they can be handled here (added in 3.00+)
            device_token = result.get("device_token", None)

            # If a device_token was returned from the API, save it to config
            if device_token:
                try:
                    config = load_config()
                    if config.get("device_token") != device_token:
                        config["device_token"] = device_token
                        save_config(config)
                        log("Device token updated from API response", None, "CONFIG")
                except Exception as e:
                    log(f"Failed to save device token from API: {e}", None, "ERROR")

            if success:
                # Only successes are cached: a failure must be re-checked next time,
                # otherwise one bad answer blocks app starts for TOKEN_CACHE_TTL
                _token_validation_cache[token_stripped] = (True, message, time.time())
                log(f"Token validated successfully: {message}", None, "CONFIG")
                return (True, message)

            # The API sometimes answers success=false for a transient server-side
            # problem (e.g. "User validation error" right after a boot): ask again
            # before reporting the token as invalid
            if attempt < max_retries - 1:
                wait_time = 5 * (attempt + 1)  # 5s, 10s
                log(f"Token validation failed: {message}, retrying in {wait_time}s (attempt {attempt + 1}/{max_retries})", None, "WARN")
                await asyncio.sleep(wait_time)
                continue

            _token_validation_cache.pop(token_stripped, None)
            log(f"Token validation failed: {message}", None, "CONFIG")
            return (False, message)

        except httpx.TimeoutException:
            if attempt < max_retries - 1:
                wait_time = 2 ** attempt
                log(f"Token validation timed out, retrying in {wait_time}s (attempt {attempt + 1}/{max_retries})", None, "WARN")
                await asyncio.sleep(wait_time)
                continue
            log("Token validation timed out after all retries", None, "ERROR")
            return (False, "Validation timeout")
        except json.JSONDecodeError:
            log("Token validation returned invalid JSON", None, "ERROR")
            return (False, "Invalid API response")
        except Exception as e:
            if attempt < max_retries - 1:
                wait_time = 2 ** attempt
                log(f"Token validation error: {str(e)}, retrying in {wait_time}s (attempt {attempt + 1}/{max_retries})", None, "WARN")
                await asyncio.sleep(wait_time)
                continue
            log(f"Token validation error: {str(e)}", None, "ERROR")
            return (False, f"Validation error: {str(e)}")

    return (False, "Validation failed after all retries")

async def notify_invalid_token(device_name: str, device_ip: str, error_message: str):
    """Sends Discord notification when device token is invalid"""
    add_discord_event(f"Token invalid for {device_name}")
    await update_discord_status_embed()
    await send_discord_webhook(f"Invalid token for {device_name} ({device_ip}): {error_message}", "Invalid Token", DISCORD_COLOR_RED)

# Device update tracking functions
def mark_device_in_update(device_id: str, update_type: str) -> None:
    """Marks a device as being in update process"""
    device_id = format_device_id(device_id)
    devices_in_update[device_id] = {
        "in_update": True,
        "update_type": update_type,
        "started_at": time.time()
    }
    log(f"Marked for {update_type} update - excluded from automatic restarts", device_id, "UPDATE")

def clear_device_update_status(device_id: str) -> None:
    """Removes the update marking from a device"""
    device_id = format_device_id(device_id)
    if device_id in devices_in_update:
        del devices_in_update[device_id]
        log("Update completed - normal monitoring restored", device_id, "UPDATE")

# ADB Functions - Optimized with connection pool
@ttl_cache(ttl=3600)
def check_adb_connection(device_id: str) -> tuple[bool, str]:
    """
    Checks ADB connection to device with enhanced reliability and retry logic.
    
    Args:
        device_id: Either serial number (USB) or IP:Port (network)
    
    Returns:
        tuple: (is_connected, error_message)
    """
    device_id = format_device_id(device_id)
    is_network_device = ":" in device_id and all(c.isdigit() or c == '.' or c == ':' for c in device_id)
    
    # Retry connection attempts with backoff
    for attempt in range(3):
        try:
            # Initial connection check
            if adb_pool.ensure_connected(device_id):
                return True, ""

            # Check if device is unauthorized (needs user confirmation on device)
            try:
                devices_result = subprocess.run(
                    ["adb", "devices"],
                    capture_output=True, text=True,
                    timeout=5
                )
                if f"{device_id}\tunauthorized" in devices_result.stdout:
                    return False, "Device unauthorized: Please confirm ADB authorization on the device"
            except Exception:
                pass

            # For network devices, try explicit reconnection
            if is_network_device:
                try:
                    # Disconnect first to reset connection state
                    subprocess.run(
                        ["adb", "disconnect", device_id],
                        capture_output=True, text=True,
                        timeout=10
                    )
                    time.sleep(0.5)  # Brief pause for cleanup

                    # Reconnect
                    connect_result = subprocess.run(
                        ["adb", "connect", device_id],
                        capture_output=True, text=True,
                        timeout=15
                    )

                    # Check for specific error patterns
                    stdout = connect_result.stdout.lower()
                    if "failed to authenticate" in stdout:
                        return False, "Authentication error: Device not authorized"
                    elif "already connected" in stdout or "connected to" in stdout:
                        # Verify the connection worked
                        if adb_pool.ensure_connected(device_id):
                            return True, ""
                        # Check if device is unauthorized after connect
                        try:
                            devices_result = subprocess.run(
                                ["adb", "devices"],
                                capture_output=True, text=True,
                                timeout=5
                            )
                            if f"{device_id}\tunauthorized" in devices_result.stdout:
                                return False, "Device unauthorized: Please confirm ADB authorization on the device"
                        except Exception:
                            pass
                    elif any(err in stdout for err in ["cannot", "failed", "refused", "unreachable"]):
                        if attempt == 2:  # Last attempt
                            return False, f"Connection failed: {connect_result.stdout.strip()}"
                        continue  # Retry

                except subprocess.TimeoutExpired:
                    if attempt == 2:
                        return False, "Connection timeout"
                    continue
            
            # Final verification
            if adb_pool.ensure_connected(device_id):
                return True, ""
                
            # Wait before retry (exponential backoff)
            if attempt < 2:
                time.sleep(1 * (2 ** attempt))
                
        except Exception as e:
            if attempt == 2:  # Last attempt
                return False, f"Critical ADB error: {str(e)}"
            time.sleep(1)
            continue
    
    return False, "Device connection failed after 3 attempts"

def format_device_id(device_id: str) -> str:
    """
    Formats a device ID for consistent use.
    
    - For IP addresses without a port, adds the default port 5555
    - For serial numbers (without colon), leaves the ID unchanged
    """
    device_id = device_id.strip()
    
    if re.match(r"^\d{1,3}\.\d{1,3}\.\d{1,3}\.\d{1,3}$", device_id):
        return f"{device_id}:5555"
    
    return device_id

SAMSUNG_POGO_PACKAGE = "com.nianticlabs.pokemongo.ares"

def pogo_type_of_package(package: Optional[str]) -> str:
    """APK type of a PoGo package: the Galaxy Store build has its own package name"""
    return "samsung" if package == SAMSUNG_POGO_PACKAGE else "google"

def pogo_type_of_device(device: dict) -> str:
    """APK type ("google" or "samsung") of a device entry from config.json"""
    return pogo_type_of_package((device.get("furtif_config") or {}).get("PackageName"))

def get_device_package_name(device_id: str) -> str:
    """
    Gets the Pokemon GO package name for the device from its Furtif config.
    Falls back to default if config is not available.
    
    Args:
        device_id: Device identifier
        
    Returns:
        str: The package name (either com.nianticlabs.pokemongo or com.nianticlabs.pokemongo.ares)
    """
    try:
        furtif_config = read_device_furtif_config(device_id)
        pkg = furtif_config.get("PackageName", "com.nianticlabs.pokemongo")
        
        # Validate package name is one of the supported options
        if pkg in ("com.nianticlabs.pokemongo", "com.nianticlabs.pokemongo.ares"):
            return pkg
        else:
            return "com.nianticlabs.pokemongo"
    except Exception as e:
        log(f"Error getting device package name, using default: {str(e)}", device_id, "CONFIG")
        return "com.nianticlabs.pokemongo"

def read_device_furtif_config(device_id: str) -> dict:
    """
    Reads the Furtif/Map World config from the device and extracts
    all relevant settings. Prefers JSON parsing; falls back to regex
    for non-JSON formats (works with both JSON and JS object format).

    Args:
        device_id: Device identifier

    Returns:
        dict: Dictionary containing the extracted config settings, empty dict on error
    """
    device_id = format_device_id(device_id)
    furtif_config = {}

    try:
        cmd = f'adb -s {device_id} shell "su -c \'base64 /data/data/com.github.furtif.furtifformaps/files/config.json\'"'
        result = subprocess.run(cmd, shell=True, capture_output=True, text=True, timeout=10)

        if not (result.returncode == 0 and result.stdout):
            log(f"Could not read Furtif config.json (returncode={result.returncode})", device_id, "CONFIG")
            return furtif_config

        try:
            raw_output = base64.b64decode(result.stdout.strip()).decode('utf-8').strip()
        except Exception as decode_err:
            log(f"Base64 decode failed, falling back to raw output: {decode_err}", device_id, "CONFIG")
            raw_output = result.stdout.strip()

        # --- Attempt 1: parse as valid JSON ---
        json_start = raw_output.find('{')
        json_end = raw_output.rfind('}')
        parsed = None
        if json_start != -1 and json_end != -1:
            try:
                parsed = json.loads(raw_output[json_start:json_end + 1])
            except json.JSONDecodeError:
                pass

        if parsed is not None:
            # Boolean fields
            for bool_key, default in [
                ("IsRotomMode", False),
                ("RotomRpcJailMode", False),
                ("RotomTryAutoStart", False),
                ("RotomCheckPgoForced", False),
                ("RotomUsesCmds", False),
                ("RotomIgnoreUnity", False),
                ("RotomUseRealPublicIp", False),
                ("AttachOrSpawn", False),
            ]:
                furtif_config[bool_key] = bool(parsed.get(bool_key, default))

            # Integer fields
            for int_key, default in [("RotomDelayLoader", 20), ("RotomMaxWorkers", 8), ("AttachDelay", 5)]:
                try:
                    furtif_config[int_key] = int(parsed.get(int_key, default))
                except (TypeError, ValueError):
                    furtif_config[int_key] = default

            # String fields
            furtif_config["DiscordData"] = str(parsed.get("DiscordData", ""))
            furtif_config["RotomSecret"] = str(parsed.get("RotomSecret", ""))
            furtif_config["RotomURL"] = str(parsed.get("RotomURL", ""))
            furtif_config["RotomDeviceName"] = str(parsed.get("RotomDeviceName", ""))
            pkg = str(parsed.get("PackageName", "com.nianticlabs.pokemongo"))
            furtif_config["PackageName"] = pkg if pkg in (
                "com.nianticlabs.pokemongo", "com.nianticlabs.pokemongo.ares"
            ) else "com.nianticlabs.pokemongo"

        else:
            # --- Attempt 2: regex fallback for non-JSON formats ---
            def _bool(key, default=False):
                m = re.search(rf'{key}["\s]*:["\s]*(true|false)', raw_output, re.IGNORECASE)
                return m.group(1).lower() == "true" if m else default

            def _str_quoted(key, default=""):
                m = re.search(rf'{key}["\s]*:\s*"([^"]*)"', raw_output)
                return m.group(1) if m else default

            def _str_bare(key, default=""):
                m = re.search(rf'{key}["\s]*:["\s]*([^,}}\s]+)', raw_output)
                return m.group(1).strip().strip('"') if m else default

            def _int(key, default):
                m = re.search(rf'{key}["\s]*:["\s]*(\d+)', raw_output)
                return int(m.group(1)) if m else default

            furtif_config["IsRotomMode"] = _bool("IsRotomMode")
            furtif_config["RotomRpcJailMode"] = _bool("RotomRpcJailMode")
            furtif_config["RotomTryAutoStart"] = _bool("RotomTryAutoStart")
            furtif_config["RotomCheckPgoForced"] = _bool("RotomCheckPgoForced")
            furtif_config["RotomUsesCmds"] = _bool("RotomUsesCmds")
            furtif_config["RotomIgnoreUnity"] = _bool("RotomIgnoreUnity")
            furtif_config["RotomUseRealPublicIp"] = _bool("RotomUseRealPublicIp")
            furtif_config["AttachOrSpawn"] = _bool("AttachOrSpawn")
            furtif_config["RotomDelayLoader"] = _int("RotomDelayLoader", 20)
            furtif_config["RotomMaxWorkers"] = _int("RotomMaxWorkers", 8)
            furtif_config["AttachDelay"] = _int("AttachDelay", 5)
            furtif_config["DiscordData"] = _str_bare("DiscordData", "")
            furtif_config["RotomSecret"] = _str_quoted("RotomSecret", "")
            furtif_config["RotomURL"] = _str_quoted("RotomURL", "")
            furtif_config["RotomDeviceName"] = _str_bare("RotomDeviceName", "")
            pkg = _str_bare("PackageName", "com.nianticlabs.pokemongo")
            furtif_config["PackageName"] = pkg if pkg in (
                "com.nianticlabs.pokemongo", "com.nianticlabs.pokemongo.ares"
            ) else "com.nianticlabs.pokemongo"

        log(
            f"Furtif config read: RotomURL={furtif_config.get('RotomURL')!r}, "
            f"RotomDelayLoader={furtif_config.get('RotomDelayLoader')}, "
            f"DiscordData={'present' if furtif_config.get('DiscordData') else 'empty'}",
            device_id, "CONFIG"
        )

    except subprocess.TimeoutExpired:
        log("Timeout reading Furtif config.json", device_id, "ERROR")
    except Exception as e:
        log(f"Error reading Furtif config: {e}", device_id, "ERROR")

    return furtif_config

def write_device_discord_token(device_id: str, token: str) -> Tuple[bool, str]:
    """
    Writes the DiscordData token to the MapWorld config on the device.
    ONLY works with valid JSON config files.
    If the config is invalid JSON, it will be DELETED so MapWorld creates a fresh one.
    
    Args:
        device_id: Device identifier
        token: The token to write (with normal '=' characters)
        
    Returns:
        Tuple[bool, str]: (success, error_message)
        Special error: "INVALID_CONFIG_DELETED" means the config was deleted and needs recreation
    """
    device_id = format_device_id(device_id)
    config_path = "/data/data/com.github.furtif.furtifformaps/files/config.json"
    
    try:
        # First, read the current config from device (using base64 to preserve special chars)
        read_cmd = f'adb -s {device_id} shell "su -c \'base64 {config_path}\'"'
        result = subprocess.run(read_cmd, shell=True, capture_output=True, text=True, timeout=10)

        if result.returncode != 0 or not result.stdout:
            return False, f"Could not read config from device: {result.stderr}"

        try:
            raw_output = base64.b64decode(result.stdout.strip()).decode('utf-8').strip()
        except Exception as decode_err:
            log(f"Base64 decode failed, falling back to raw output: {decode_err}", device_id, "CONFIG")
            raw_output = result.stdout.strip()
        
        # Check if config has content
        if not raw_output or '{' not in raw_output:
            return False, "Config file is empty or invalid"
        
        # Find JSON boundaries
        json_start = raw_output.find('{')
        json_end = raw_output.rfind('}')
        
        if json_start == -1 or json_end == -1:
            return False, "Could not find JSON boundaries in config"
        
        config_content = raw_output[json_start:json_end + 1]
        
        # Try to parse as JSON - ONLY accept valid JSON, no fixing attempts
        device_config = None
        try:
            device_config = json.loads(config_content)
            log("Config parsed as valid JSON", device_id, "CONFIG")
        except json.JSONDecodeError as e:
            log(f"Config is NOT valid JSON: {e}", device_id, "ERROR")
            log("DELETING invalid config - MapWorld must create a new one", device_id, "CONFIG")
            
            # Delete the invalid config file
            delete_cmd = f'adb -s {device_id} shell "su -c \'rm -f {config_path}\'"'
            delete_result = subprocess.run(delete_cmd, shell=True, capture_output=True, text=True, timeout=10)
            
            if delete_result.returncode == 0:
                log("Invalid config file deleted successfully", device_id, "CONFIG")
                return False, "INVALID_CONFIG_DELETED"
            else:
                return False, f"Config is invalid JSON and could not be deleted: {delete_result.stderr}"
        
        # At this point we have a valid device_config dict
        # Update the DiscordData field
        device_config["DiscordData"] = token
        
        # Convert back to JSON (ensure_ascii=True converts = to \u003d)
        new_content = json.dumps(device_config, ensure_ascii=True)
        
        # Double-check the output is valid JSON before writing
        try:
            verify = json.loads(new_content)
            if "DiscordData" not in verify:
                return False, "Safety check failed: DiscordData missing from output"
            log(f"Output verified: valid JSON with {len(verify)} keys", device_id, "CONFIG")
        except json.JSONDecodeError as e:
            return False, f"Safety check failed: Output is not valid JSON: {e}"
        
        # Write the new config to a temp file locally, then push to device
        temp_local = tempfile.NamedTemporaryFile(mode='w', suffix='.json', delete=False, encoding='utf-8')
        try:
            temp_local.write(new_content)
            temp_local.close()
            
            # Push to device temp location
            temp_remote = "/data/local/tmp/mapworld_config_temp.json"
            push_cmd = f'adb -s {device_id} push "{temp_local.name}" {temp_remote}'
            push_result = subprocess.run(push_cmd, shell=True, capture_output=True, text=True, timeout=10)
            
            if push_result.returncode != 0:
                return False, f"Failed to push config to device: {push_result.stderr}"
            
            # Move temp file to final location with root permissions
            move_cmd = f'adb -s {device_id} shell "su -c \'cp {temp_remote} {config_path} && chmod 660 {config_path} && rm -f {temp_remote}\'"'
            move_result = subprocess.run(move_cmd, shell=True, capture_output=True, text=True, timeout=10)
            
            if move_result.returncode != 0:
                return False, f"Failed to move config on device: {move_result.stderr}"
            
            log("Successfully wrote DiscordData token to device (valid JSON)", device_id, "CONFIG")
            return True, ""
            
        finally:
            # Clean up local temp file
            try:
                os.unlink(temp_local.name)
            except:
                pass
        
    except subprocess.TimeoutExpired:
        return False, "Timeout while writing to device"
    except Exception as e:
        return False, f"Error writing token to device: {str(e)}"

def write_device_furtif_config(device_id: str, config_updates: dict) -> Tuple[bool, str]:
    """
    Writes Rotom/Furtif config fields to the MapWorld config on the device.
    ONLY works with valid JSON config files.
    If the config is invalid JSON, it will be DELETED so MapWorld creates a fresh one.

    Args:
        device_id: Device identifier
        config_updates: Dict of fields to update in the device config

    Returns:
        Tuple[bool, str]: (success, error_message)
        Special error: "INVALID_CONFIG_DELETED" means the config was deleted and needs recreation
    """
    device_id = format_device_id(device_id)
    config_path = "/data/data/com.github.furtif.furtifformaps/files/config.json"

    try:
        read_cmd = f'adb -s {device_id} shell "su -c \'base64 {config_path}\'"'
        result = subprocess.run(read_cmd, shell=True, capture_output=True, text=True, timeout=10)

        if result.returncode != 0 or not result.stdout:
            return False, f"Could not read config from device: {result.stderr}"

        try:
            raw_output = base64.b64decode(result.stdout.strip()).decode('utf-8').strip()
        except Exception as decode_err:
            log(f"Base64 decode failed, falling back to raw output: {decode_err}", device_id, "CONFIG")
            raw_output = result.stdout.strip()

        if not raw_output or '{' not in raw_output:
            return False, "Config file is empty or invalid"

        json_start = raw_output.find('{')
        json_end = raw_output.rfind('}')

        if json_start == -1 or json_end == -1:
            return False, "Could not find JSON boundaries in config"

        config_content = raw_output[json_start:json_end + 1]

        try:
            device_config = json.loads(config_content)
            log("Config parsed as valid JSON", device_id, "CONFIG")
        except json.JSONDecodeError as e:
            log(f"Config is NOT valid JSON: {e}", device_id, "ERROR")
            log("DELETING invalid config - MapWorld must create a new one", device_id, "CONFIG")
            delete_cmd = f'adb -s {device_id} shell "su -c \'rm -f {config_path}\'"'
            delete_result = subprocess.run(delete_cmd, shell=True, capture_output=True, text=True, timeout=10)
            if delete_result.returncode == 0:
                log("Invalid config file deleted successfully", device_id, "CONFIG")
                return False, "INVALID_CONFIG_DELETED"
            else:
                return False, f"Config is invalid JSON and could not be deleted: {delete_result.stderr}"

        device_config.update(config_updates)

        new_content = json.dumps(device_config, ensure_ascii=True)

        try:
            verify = json.loads(new_content)
            log(f"Output verified: valid JSON with {len(verify)} keys", device_id, "CONFIG")
        except json.JSONDecodeError as e:
            return False, f"Safety check failed: Output is not valid JSON: {e}"

        temp_local = tempfile.NamedTemporaryFile(mode='w', suffix='.json', delete=False, encoding='utf-8')
        try:
            temp_local.write(new_content)
            temp_local.close()

            temp_remote = "/data/local/tmp/mapworld_config_temp.json"
            push_cmd = f'adb -s {device_id} push "{temp_local.name}" {temp_remote}'
            push_result = subprocess.run(push_cmd, shell=True, capture_output=True, text=True, timeout=10)

            if push_result.returncode != 0:
                return False, f"Failed to push config to device: {push_result.stderr}"

            move_cmd = f'adb -s {device_id} shell "su -c \'cp {temp_remote} {config_path} && chmod 660 {config_path} && rm -f {temp_remote}\'"'
            move_result = subprocess.run(move_cmd, shell=True, capture_output=True, text=True, timeout=10)

            if move_result.returncode != 0:
                return False, f"Failed to move config on device: {move_result.stderr}"

            log("Successfully wrote Rotom config to device", device_id, "CONFIG")
            return True, ""

        finally:
            try:
                os.unlink(temp_local.name)
            except:
                pass

    except subprocess.TimeoutExpired:
        return False, "Timeout while writing to device"
    except Exception as e:
        return False, f"Error writing config to device: {str(e)}"

async def ensure_device_token(device_id: str, max_retries: int = 3) -> Tuple[bool, str, dict]:
    """
    Ensures the device has the correct DiscordData token before starting MapWorld.
    First validates the token against the API, then compares with device and syncs if needed.
    If token validation fails, sends Discord notification and blocks app startup.

    Args:
        device_id: Device identifier
        max_retries: Number of retry attempts if writing fails

    Returns:
        Tuple[bool, str, dict]: (success, error_message, furtif_config)
    """
    device_id = format_device_id(device_id)
    
    # Load the stored token from Rotomina config
    config = load_config()
    stored_token = config.get("device_token", "").strip()
    
    # If no token is configured, skip the check
    if not stored_token:
        log("No device token configured, skipping token check", device_id, "CONFIG")
        return True, "", {}
    
    # Get device details for Discord notification
    device_details = get_device_details(device_id)
    device_name = device_details.get("display_name", device_id.split(":")[0] if ":" in device_id else device_id)
    
    # Validate token against API before proceeding
    log("Validating device token against API", device_id, "CONFIG")
    is_valid, message = await validate_device_token(stored_token)
    
    if not is_valid:
        log(f"Token validation failed: {message}", device_id, "ERROR")
        
        # Send Discord notification about invalid token
        await notify_invalid_token(device_name, device_id, message)
        
        return False, f"Token validation failed: {message}", {}
    
    log(f"Token validated successfully: {message}", device_id, "CONFIG")
    
    # Read current config from device
    furtif_config = read_device_furtif_config(device_id)
    
    if not furtif_config:
        log("Could not read device config, will attempt to write token anyway", device_id, "CONFIG")
        device_token = ""
    else:
        device_token = furtif_config.get("DiscordData", "").strip()
    
    # Compare tokens (both should have normal '=' after JSON parsing)
    if device_token == stored_token:
        log("Device token matches stored token, no update needed", device_id, "CONFIG")
        return True, "", furtif_config
    
    # Tokens don't match, need to write the correct token
    log(f"Device token mismatch, updating device config", device_id, "CONFIG")
    
    for attempt in range(max_retries):
        success, error = write_device_discord_token(device_id, stored_token)
        
        if success:
            # Verify the write was successful
            await asyncio.sleep(1)
            verify_config = read_device_furtif_config(device_id)
            if verify_config and verify_config.get("DiscordData", "").strip() == stored_token:
                log("Token successfully written and verified", device_id, "CONFIG")
                return True, "", verify_config
            else:
                log(f"Token verification failed, attempt {attempt + 1}/{max_retries}", device_id, "ERROR")
        
        elif error == "INVALID_CONFIG_DELETED":
            # Special case: config was invalid JSON and has been deleted
            # We need to start MapWorld briefly so it creates a new valid config
            log("Invalid config was deleted, starting MapWorld to create new config", device_id, "CONFIG")
            
            # Start MapWorld app (just launch it, don't do full login flow)
            start_cmd = f'adb -s {device_id} shell "am start -n com.github.furtif.furtifformaps/com.github.furtif.furtifformaps.MainActivity"'
            subprocess.run(start_cmd, shell=True, capture_output=True, text=True, timeout=10)
            
            # Wait for app to create config
            log("Waiting 10 seconds for MapWorld to create new config", device_id, "CONFIG")
            await asyncio.sleep(10)
            
            # Stop MapWorld
            await stop_apps(device_id, stop_pogo=False)
            
            # Now try to write the token again
            log("Retrying token write after config recreation", device_id, "CONFIG")
            success_retry, error_retry = write_device_discord_token(device_id, stored_token)
            
            if success_retry:
                # Verify
                await asyncio.sleep(1)
                verify_config = read_device_furtif_config(device_id)
                if verify_config and verify_config.get("DiscordData", "").strip() == stored_token:
                    log("Token successfully written after config recreation", device_id, "CONFIG")
                    return True, "", verify_config
            
            log(f"Token write failed after config recreation: {error_retry}", device_id, "ERROR")
        else:
            log(f"Failed to write token (attempt {attempt + 1}/{max_retries}): {error}", device_id, "ERROR")
        
        if attempt < max_retries - 1:
            await asyncio.sleep(2)
    
    return False, f"Failed to update device token after {max_retries} attempts", {}

# Optimized version of get_device_details that uses VersionManager
def get_device_details(device_id: str) -> dict:
    """
    Optimized version of get_device_details that uses VersionManager
    to minimize ADB calls for version information.
    
    Furtif config handling:
    - If no furtif_config stored yet: Read once from device and save
    - If furtif_config already stored: Use stored config (no device read)
    - Fresh config is read on every app start in optimized_app_start()
    """
    try:
        config_data = load_config()
        device = next((d for d in config_data["devices"] if d["ip"] == device_id), None)
        is_new_device = device is None

        if not device:
            if ":" in device_id:
                display_name = device_id.split(":")[0]
            else:
                display_name = f"Device-{device_id[-4:]}" if len(device_id) > 4 else device_id
                
            device = {"ip": device_id, "display_name": display_name}
            config_data["devices"].append(device)
            save_config(config_data)

        details = {
            "display_name": device.get("display_name", device_id),
            "pogo_version": "N/A",
            "mitm_version": "N/A",
            "module_version": "N/A"
        }

        # Check if furtif_config is already stored
        stored_furtif_config = device.get("furtif_config", {})
        
        # If new device or no stored config yet, read from device once
        if is_new_device or not stored_furtif_config:
            log("Reading Furtif config (first time or missing)", device_id, "CONFIG")
            furtif_config = read_device_furtif_config(device_id)
            if furtif_config:
                stored_furtif_config = furtif_config
                # Update display_name from fresh config
                new_name = furtif_config.get("RotomDeviceName", "").strip()
                if new_name:
                    device["display_name"] = new_name
                    details["display_name"] = new_name
        else:
            # Use stored config, update display_name if needed
            stored_name = stored_furtif_config.get("RotomDeviceName", "").strip()
            if stored_name and stored_name != device.get("display_name"):
                device["display_name"] = stored_name
                details["display_name"] = stored_name

        # Get version info from VersionManager
        version_info = version_manager.get_version_info(device_id)
        if version_info:
            details["pogo_version"] = version_info.get("pogo_version", "N/A")
            details["mitm_version"] = version_info.get("mitm_version", "N/A")
            details["module_version"] = version_info.get("module_version", "N/A")

        # Save details and furtif_config (if we read a new one)
        update_device_info(device_id, details, stored_furtif_config if stored_furtif_config else None)
        return details
    except Exception as e:
        log(f"Device detail error: {str(e)}", device_id, "ERROR")
        return {
            "display_name": device.get("display_name", device_id.split(":")[0] if ":" in device_id else device_id) if device else device_id,
            "pogo_version": "N/A",
            "mitm_version": "N/A",
            "module_version": "N/A"
        }

def ensure_adb_keys() -> str:
    """
    Ensures both ADB private and public keys exist and returns the public key content.
    If keys don't exist or are empty, they are generated.
    Works correctly in Docker/Ubuntu environments.
    
    Returns:
        str: The ADB public key content or empty string if generation fails.
    """
    try:
        if platform.system() == "Windows":
            android_dir = os.path.expanduser("~\\.android")
            adb_private_key = os.path.join(android_dir, "adbkey")
            adb_public_key = os.path.join(android_dir, "adbkey.pub")
        else:
            android_dir = "/root/.android"
            adb_private_key = os.path.join(android_dir, "adbkey")
            adb_public_key = os.path.join(android_dir, "adbkey.pub")
        
        if not os.path.exists(android_dir):
            log(f"Creating Android directory: {android_dir}", None, "CONFIG")
            os.makedirs(android_dir, exist_ok=True)
        
        private_key_exists = os.path.exists(adb_private_key) and os.path.getsize(adb_private_key) > 0
        
        public_key_exists = os.path.exists(adb_public_key) and os.path.getsize(adb_public_key) > 0
        
        if not private_key_exists:
            log("Private ADB key not found, generating new keys", None, "CONFIG")
            try:
                subprocess.run(["adb", "keygen", adb_private_key], check=True, timeout=TimeoutConfig.ADB_KEYGEN)
                private_key_exists = os.path.exists(adb_private_key) and os.path.getsize(adb_private_key) > 0
                log(f"Generated private key with adb keygen: {private_key_exists}", None, "CONFIG")
            except (subprocess.SubprocessError, FileNotFoundError) as e:
                log(f"adb keygen failed: {str(e)}, trying alternative approach", None, "CONFIG")
                
                try:
                    subprocess.run(
                        ["openssl", "genrsa", "-out", adb_private_key, "2048"],
                        check=True, timeout=10
                    )
                    private_key_exists = os.path.exists(adb_private_key) and os.path.getsize(adb_private_key) > 0
                    log(f"Generated private key with OpenSSL: {private_key_exists}", None, "CONFIG")
                except (subprocess.SubprocessError, FileNotFoundError) as e:
                    log(f"Failed to generate private key with OpenSSL: {str(e)}", None, "ERROR")
        
        if private_key_exists and not public_key_exists:
            log("Public key not found, generating from private key", None, "CONFIG")
            try:
                subprocess.run(
                    ["openssl", "rsa", "-in", adb_private_key, "-pubout", "-out", adb_public_key],
                    check=True, timeout=10
                )
                public_key_exists = os.path.exists(adb_public_key) and os.path.getsize(adb_public_key) > 0
                log(f"Generated public key: {public_key_exists}", None, "CONFIG")
            except (subprocess.SubprocessError, FileNotFoundError) as e:
                log(f"Failed to generate public key: {str(e)}", None, "ERROR")
        
        if public_key_exists:
            with open(adb_public_key, "r", encoding="utf-8") as f:
                content = f.read().strip()
                log(f"Found ADB public key ({len(content)} bytes)", None, "CONFIG")
                return content
        else:
            log("Failed to ensure ADB keys exist", None, "ERROR")
            return ""
    except Exception as e:
        log(f"Error ensuring ADB keys: {str(e)}", None, "ERROR")
        traceback.print_exc()
        return ""

def sync_system_adb_key():
    """
    Synchronizes the system ADB key from /root/.android/adbkey.pub to BASE_DIR/data/adb/adbkey.pub
    This ensures that the system key is also available in the additional keys directory.
    """
    try:
        if platform.system() == "Windows":
            system_key_path = os.path.expanduser("~\\.android\\adbkey.pub")
        else:
            system_key_path = "/root/.android/adbkey.pub"
        
        additional_keys_dir = BASE_DIR / "data" / "adb"
        target_key_path = additional_keys_dir / "adbkey.pub"
        
        if not os.path.exists(system_key_path):
            log(f"System ADB key not found at {system_key_path}", None, "CONFIG")
            return False
        
        if not additional_keys_dir.exists():
            log(f"Creating additional keys directory: {additional_keys_dir}", None, "CONFIG")
            additional_keys_dir.mkdir(parents=True, exist_ok=True)
        
        with open(system_key_path, "r", encoding="utf-8") as f:
            key_content = f.read().strip()
            
        if not key_content:
            log("System ADB key is empty, nothing to sync", None, "CONFIG")
            return False
            
        with open(target_key_path, "w", encoding="utf-8") as f:
            f.write(key_content)
            
        log(f"Synchronized system ADB key to {target_key_path}", None, "CONFIG")
        return True
            
    except Exception as e:
        log(f"Error synchronizing system ADB key: {str(e)}", None, "ERROR")
        return False

# Optimized ADB Authorization
async def stop_apps(device_id: str, stop_pogo: bool = True, stop_mapworld: bool = True) -> bool:
    """
    Stops Pokemon GO and/or MapWorld on the device.

    Args:
        device_id: Device identifier
        stop_pogo: Whether to stop Pokemon GO (default: True)
        stop_mapworld: Whether to stop MapWorld (default: True)

    Returns:
        bool: True if stop commands succeeded, False otherwise
    """
    device_id = format_device_id(device_id)

    commands = []
    if stop_mapworld:
        commands.append("am force-stop com.github.furtif.furtifformaps")
    if stop_pogo:
        pogo_package = get_device_package_name(device_id)
        commands.append(f"am force-stop {pogo_package}")

    if not commands:
        return True

    stop_cmd = "; ".join(commands)
    stop_result = adb_pool.execute_command(device_id, ["adb", "shell", stop_cmd])

    if stop_result.returncode != 0:
        log(f"Warning: Failed to stop apps: {stop_result.stderr}", device_id, "LOGIN")
        return False

    await asyncio.sleep(2)
    return True

# Optimized App Start and Login Sequence
async def optimized_app_start(device_id: str, run_login: bool = True) -> bool:
    """
    Starts MapWorld and Pokemon GO on the device.
    
    Prerequisites:
    - Device token must be configured in Rotomina settings
    - Token is automatically synced to device before app start
    
    Flow:
    1. Verify device is in config
    2. Ensure ADB connection
    3. Sync device token (ensure_device_token)
    4. Stop both apps
    5. Start MapWorld
    6. Execute start sequence based on RotomTryAutoStart setting
    
    Args:
        device_id: Device identifier
        run_login: Whether to perform the start sequence (default: True)
        
    Returns:
        bool: True if startup successful, False otherwise
    """
    device_id = format_device_id(device_id)
    
    try:
        # Verify this device is in the config
        config = load_config()
        device = next((dev for dev in config.get("devices", []) if dev["ip"] == device_id), None)
        if not device:
            log("Not found in config, not starting app", device_id, "LOGIN")
            return False
        
        # Ensure ADB connection
        if not adb_pool.ensure_connected(device_id):
            log("Cannot establish ADB connection, app start failed", device_id, "ERROR")
            return False
        
        # Ensure device has correct token before starting app (also returns device config)
        token_success, token_error, furtif_config = await ensure_device_token(device_id)
        if not token_success:
            log(f"Failed to ensure device token: {token_error}", device_id, "ERROR")
            return False

        # If ensure_device_token didn't return a config (e.g. no token configured), read it now
        if not furtif_config:
            furtif_config = read_device_furtif_config(device_id)

        # Check if IsRotomMode is enabled - if not, device should not auto-start
        if furtif_config and not furtif_config.get("IsRotomMode", False):
            log("Device is not in Rotom mode, skipping auto-start", device_id, "LOGIN")
            return False

        # Update stored config
        if furtif_config:
            update_device_info(device_id, {
                "display_name": device.get("display_name", device_id),
                "pogo_version": device.get("pogo_version", "N/A"),
                "mitm_version": device.get("mitm_version", "N/A"),
                "module_version": device.get("module_version", "N/A")
            }, furtif_config)

        # Force stop both apps
        await stop_apps(device_id)
        
        # Start Furtif app
        start_result = adb_pool.execute_command(
            device_id,
            ["adb", "shell", "am start -n com.github.furtif.furtifformaps/com.github.furtif.furtifformaps.MainActivity"]
        )
        
        if start_result.returncode != 0:
            log(f"Failed to start MITM app: {start_result.stderr}", device_id, "ERROR")
            return False
        
        if not run_login:
            return True
            
        # Wait for app to load
        await asyncio.sleep(5)

        # Execute start sequence with Furtif config
        start_success = await optimized_login_sequence(device_id, furtif_config=furtif_config)
        
        if start_success:
            log("Apps started successfully", device_id, "LOGIN")
            return True
        else:
            log("App start sequence failed", device_id, "ERROR")
            return False
            
    except Exception as e:
        log(f"Error in optimized app start: {str(e)}", device_id, "ERROR")
        return False

async def optimized_login_sequence(device_id: str, max_retries: int = 3, furtif_config: dict = None) -> bool:
    """
    Simplified start sequence for MapWorld.
    
    Prerequisites:
    - Device token must already be on the device (handled by ensure_device_token)
    - No Discord login is needed
    
    Behavior based on RotomTryAutoStart:
    - TRUE:  Wait 40 seconds for automatic startup, verify apps running
    - FALSE: Click "Recheck Service Status" -> "Start service", wait 40 seconds
    
    On failure (crash): Restart MapWorld and retry (max 3 attempts)
    After all retries fail: Wait 5 minutes, then one final attempt

    Args:
        device_id: Device identifier
        max_retries: Maximum number of retry attempts (default: 3)
        furtif_config: MapWorld config settings (for RotomTryAutoStart)

    Returns:
        bool: True if apps started successfully, False otherwise
    """
    device_id = format_device_id(device_id)
    temp_dir = Path(tempfile.mkdtemp())
    
    # Determine startup mode from furtif_config
    autostart_enabled = furtif_config.get("RotomTryAutoStart", False) if furtif_config else False
    
    log(f"Start sequence: RotomTryAutoStart={autostart_enabled}", device_id, "LOGIN")

    try:
        async def find_and_tap_element(search_terms: list, max_attempts: int = 5,
                                      wait_time: int = 2, just_check: bool = False):
            """Searches UI dump for elements matching search terms and taps them"""
            dump_file = temp_dir / "dump.xml"

            for attempt in range(max_attempts):
                try:
                    dump_cmd = 'uiautomator dump /sdcard/dump.xml'
                    dump_result = adb_pool.execute_command(device_id, ["adb", "shell", dump_cmd])

                    if "ERROR" in dump_result.stdout:
                        await asyncio.sleep(wait_time)
                        continue

                    pull_cmd = ["adb", "pull", "/sdcard/dump.xml", str(dump_file)]
                    pull_result = adb_pool.execute_command(device_id, pull_cmd)

                    if pull_result.returncode != 0 or not dump_file.exists():
                        await asyncio.sleep(wait_time)
                        continue

                    try:
                        if dump_file.stat().st_size < 100:
                            await asyncio.sleep(wait_time)
                            continue

                        with open(dump_file, 'r', encoding='utf-8') as f:
                            content = f.read()

                        if not content.strip().startswith('<?xml') or 'hierarchy' not in content:
                            await asyncio.sleep(wait_time)
                            continue

                        tree = ET.parse(dump_file)
                        root = tree.getroot()

                        if root.tag != 'hierarchy' or len(root) == 0:
                            await asyncio.sleep(wait_time)
                            continue

                    except (ET.ParseError, UnicodeDecodeError, OSError):
                        await asyncio.sleep(wait_time)
                        continue

                    # Search for matches
                    for elem in root.iter("node"):
                        elem_text = elem.get("text", "")
                        if not elem_text:
                            continue

                        elem_text_lower = elem_text.lower()

                        found_match = False
                        for term in search_terms:
                            term_lower = term.lower()
                            if term_lower == elem_text_lower or term_lower in elem_text_lower:
                                found_match = True
                                break

                        if found_match:
                            if just_check:
                                return True

                            if elem.get("clickable") == "true" and elem.get("enabled") == "true":
                                bounds = elem.get("bounds", "")
                                match = re.match(r'\[(\d+),(\d+)\]\[(\d+),(\d+)\]', bounds)
                                if match:
                                    x1, y1, x2, y2 = map(int, match.groups())
                                    center_x, center_y = (x1 + x2) // 2, (y1 + y2) // 2
                                    tap_cmd = f'input tap {center_x} {center_y}'
                                    adb_pool.execute_command(device_id, ["adb", "shell", tap_cmd])
                                    log(f"Tapped '{elem_text}' at ({center_x}, {center_y})", device_id, "LOGIN")
                                    return True

                except Exception:
                    pass

                await asyncio.sleep(wait_time)

            return False

        async def check_apps_running():
            """Checks if both PoGo and MapWorld are running"""
            pogo_package = get_device_package_name(device_id)
            check_cmd = f'pidof {pogo_package}; echo "---SEPARATOR---"; pidof com.github.furtif.furtifformaps'
            result = adb_pool.execute_command(device_id, ["adb", "shell", check_cmd])

            sections = result.stdout.split("---SEPARATOR---")
            pogo_running = len(sections) > 0 and sections[0].strip().isdigit()
            mitm_running = len(sections) > 1 and sections[1].strip().isdigit()

            return pogo_running and mitm_running

        async def restart_mapworld():
            """Restarts MapWorld app"""
            log("Restarting MapWorld", device_id, "LOGIN")
            await stop_apps(device_id, stop_pogo=False)
            
            start_cmd = "am start -n com.github.furtif.furtifformaps/com.github.furtif.furtifformaps.MainActivity"
            adb_pool.execute_command(device_id, ["adb", "shell", start_cmd])
            await asyncio.sleep(5)

        async def attempt_start():
            """
            Single attempt to start the apps.
            Returns True if apps are running, False otherwise.
            """
            if autostart_enabled:
                # Autostart mode: Just wait for automatic startup
                # MapWorld waits 10 sec for user input, then starts automatically
                log("Autostart mode - waiting 40 seconds for automatic startup", device_id, "LOGIN")
                await asyncio.sleep(40)
            else:
                # Manual mode: Click buttons to start
                log("Manual mode - clicking start buttons", device_id, "LOGIN")
                await asyncio.sleep(5)  # Wait for UI to load
                
                recheck_success = await find_and_tap_element(["Recheck Service Status"], max_attempts=3)
                if recheck_success:
                    await asyncio.sleep(2)
                    start_success = await find_and_tap_element(["Start service"], max_attempts=3)
                    if start_success:
                        log("Clicked Start service, waiting 40 seconds", device_id, "LOGIN")
                        await asyncio.sleep(40)
                    else:
                        log("Could not find 'Start service' button", device_id, "ERROR")
                        return False
                else:
                    log("Could not find 'Recheck Service Status' button", device_id, "ERROR")
                    return False
            
            # Check if apps are running
            if await check_apps_running():
                log("Both apps are running successfully", device_id, "LOGIN")
                return True
            else:
                log("Apps not running after wait period", device_id, "LOGIN")
                return False

        # === Main retry loop ===
        for attempt in range(max_retries):
            log(f"Start attempt {attempt + 1}/{max_retries}", device_id, "LOGIN")
            
            if await attempt_start():
                return True
            
            # Apps not running - restart MapWorld and try again
            if attempt < max_retries - 1:
                log(f"Attempt {attempt + 1} failed, restarting MapWorld", device_id, "LOGIN")
                await restart_mapworld()

        # All retries failed - wait 5 minutes before final attempt
        log(f"All {max_retries} attempts failed, waiting 5 minutes for final attempt", device_id, "LOGIN")
        await asyncio.sleep(300)  # 5 minutes
        
        # Final attempt after delay
        log("Final attempt after 5 minute delay", device_id, "LOGIN")
        await restart_mapworld()
        
        if await attempt_start():
            log("Final attempt successful", device_id, "LOGIN")
            return True
        
        log("Start sequence failed completely", device_id, "ERROR")
        return False

    except Exception as e:
        log(f"Error in start sequence: {str(e)}", device_id, "ERROR")
        return False
    finally:
        shutil.rmtree(temp_dir, ignore_errors=True)


def fetch_pogo_from_mirror(mirror_url: str, seen_versions: set):
    """Fetch PoGO versions from a mirror URL"""
    processed = []
    try:
        response = httpx.get(
            f"{mirror_url}/index.json",
            timeout=10
        )
        if response.status_code == 200:
            versions_data = response.json()
            for entry in versions_data:
                if entry.get("arch") != DEFAULT_ARCH:
                    continue
                clean_version = entry["version"].replace(".apkm", "")
                if clean_version not in seen_versions:
                    processed.append({
                        "version": clean_version,
                        "filename": f"com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{clean_version}.apkm",
                        "url": f"{mirror_url}/apks/com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{clean_version}.apkm",
                        "date": entry.get("date", ""),
                        "arch": DEFAULT_ARCH,
                        "source": mirror_url
                    })
                    seen_versions.add(clean_version)
        else:
            log(f"Mirror returned status code {response.status_code}", None, "ERROR")
    except Exception as e:
        log(f"Mirror check error for {mirror_url}: {str(e)}", None, "ERROR")
    return processed

def fetch_pogo_from_github(repo: str, source_name: str, seen_versions: set):
    """Fetch PoGO versions from a GitHub repo releases"""
    processed = []
    try:
        api_url = f"https://api.github.com/repos/{repo}/releases?per_page=10"
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
            "Accept": "application/vnd.github.v3+json"
        }
        response = httpx.get(api_url, headers=headers, timeout=10)
        
        if response.status_code == 200:
            releases = response.json()
            for release in releases:
                if not isinstance(release, dict):
                    continue
                
                # Find .apkm asset
                assets = release.get("assets", [])
                apkm_asset = next(
                    (asset for asset in assets
                     if isinstance(asset, dict) and 
                     asset.get("name", "").endswith(".apkm")),
                    None
                )
                if not apkm_asset:
                    continue

                name = apkm_asset.get("name", "").strip()
                if not name:
                    continue

                parsed = parse_pogo_apkm_filename(name)
                if not parsed:
                    continue

                version, arch = parsed
                if version in seen_versions:
                    continue

                filename = f"com.nianticlabs.pokemongo_{arch}_{version}.apkm"
                processed.append({
                    "version": version,
                    "filename": filename,
                    "url": apkm_asset.get("browser_download_url"),
                    "date": release.get("published_at", ""),
                    "arch": arch,
                    "source": source_name,
                    "source_repo": repo
                })
                seen_versions.add(version)
                    
        elif response.status_code == 403:
            log(f"GitHub API rate limit exceeded for {source_name}", None, "API")
        elif response.status_code == 404:
            log(f"GitHub repository not found: {repo}", None, "ERROR")
        else:
            log(f"GitHub API HTTP {response.status_code} for {source_name}", None, "API")
            
    except Exception as e:
        log(f"GitHub fetch error for {source_name}: {str(e)}", None, "ERROR")
    
    return processed


def parse_pogo_apkm_filename(filename: str) -> Optional[Tuple[str, str]]:
    """Parse PoGO APKM filenames and return (version, arch)."""
    name = Path(filename).name

    match = re.match(r'^com\.nianticlabs\.pokemongo_([^_]+)_(\d+\.\d+\.\d+)\.apkm$', name)
    if match:
        return match.group(2), match.group(1)

    match = re.match(
        r'^com\.nianticlabs\.pokemongo_(\d+\.\d+\.\d+(?:-[^_]+)?)_([^_]+)\.apkm$',
        name
    )
    if match:
        version_match = re.search(r'(\d+\.\d+\.\d+)', match.group(1))
        arch = match.group(2)
        if version_match:
            return version_match.group(1), arch

    version_match = re.search(r'(\d+\.\d+\.\d+)', name)
    arch_match = re.search(r'(arm64-v8a|armeabi-v7a|x86_64|x86)', name)
    if version_match:
        return version_match.group(1), arch_match.group(1) if arch_match else DEFAULT_ARCH

    return None


def get_available_google_versions() -> List[Dict]:
    """Get Google/APKM versions from configured sources and local files"""
    processed = []
    seen_versions = set()
    
    # Get configured sources from config
    config = load_config()
    sources = config.get("pogo_sources", [])
    enabled_sources = [s for s in sources if s.get("enabled", True)]
    
    if not enabled_sources:
        log("No enabled PoGO sources found, using default", None, "CONFIG")
        enabled_sources = [{"name": "UnownHash Mirror", "type": "mirror", "url": POGO_MIRROR_URL, "enabled": True}]
    
    # 1. Fetch from all enabled sources
    for source in enabled_sources:
        source_type = source.get("type", "mirror")
        source_name = source.get("name", "Unknown")
        
        if source_type == "mirror":
            mirror_url = source.get("url", "")
            if mirror_url:
                log(f"Fetching PoGO versions from mirror: {source_name}", None, "API")
                versions = fetch_pogo_from_mirror(mirror_url, seen_versions)
                # Tag as Google versions
                for v in versions:
                    v["apk_type"] = "google"
                    v["type_label"] = "G"
                processed.extend(versions)
        elif source_type == "github":
            repo = source.get("repo", "")
            if repo:
                log(f"Fetching PoGO versions from GitHub: {source_name}", None, "API")
                versions = fetch_pogo_from_github(repo, source_name, seen_versions)
                # Tag as Google versions
                for v in versions:
                    v["apk_type"] = "google"
                    v["type_label"] = "G"
                processed.extend(versions)
    
    # 2. Include locally available APKM files
    try:
        if APK_DIR.exists():
            for apkm_file in APK_DIR.glob("com.nianticlabs.pokemongo_*.apkm"):
                parsed = parse_pogo_apkm_filename(apkm_file.name)
                if not parsed:
                    continue

                local_version, arch = parsed
                if local_version not in seen_versions:
                    processed.append({
                        "version": local_version,
                        "filename": apkm_file.name,
                        "url": "",
                        "date": "",
                        "arch": arch,
                        "source": "local",
                        "apk_type": "google",
                        "type_label": "G"
                    })
                    seen_versions.add(local_version)
    except Exception as e:
        log(f"Error scanning local APKM files: {str(e)}", None, "ERROR")
    
    return processed

def get_available_samsung_versions() -> List[Dict]:
    """Get Samsung/APK versions from local S_APK_DIR"""
    processed = []
    seen_versions = set()
    
    # Scan local Samsung APK files
    try:
        if S_APK_DIR.exists():
            for apk_file in S_APK_DIR.glob("com.nianticlabs.pokemongo_*.apk"):
                # Pattern: com.nianticlabs.pokemongo_<arch>_<version>.apk
                match = re.search(r'com\.nianticlabs\.pokemongo_[^_]+_(.+)\.apk', apk_file.name)
                if match:
                    local_version = match.group(1)
                    if local_version not in seen_versions:
                        processed.append({
                            "version": local_version,
                            "filename": apk_file.name,
                            "url": "",
                            "date": "",
                            "arch": DEFAULT_ARCH,
                            "source": "local",
                            "apk_type": "samsung",
                            "type_label": "S"
                        })
                        seen_versions.add(local_version)
    except Exception as e:
        log(f"Error scanning local Samsung APK files: {str(e)}", None, "ERROR")
    
    return processed


def get_available_local_google_versions() -> List[Dict]:
    """Get Google/APKM versions from local APK_DIR only"""
    processed = []
    seen_versions = set()

    try:
        if APK_DIR.exists():
            for apkm_file in APK_DIR.glob("com.nianticlabs.pokemongo_*.apkm"):
                parsed = parse_pogo_apkm_filename(apkm_file.name)
                if not parsed:
                    continue

                local_version, arch = parsed
                if local_version not in seen_versions:
                    processed.append({
                        "version": local_version,
                        "filename": apkm_file.name,
                        "url": "",
                        "date": "",
                        "arch": arch,
                        "source": "local",
                        "apk_type": "google",
                        "type_label": "G"
                    })
                    seen_versions.add(local_version)
    except Exception as e:
        log(f"Error scanning local APKM files: {str(e)}", None, "ERROR")

    return processed


def get_available_mitm_versions() -> List[Dict]:
    """Get available MITM (MapWorld) versions from local APK directory"""
    processed = []
    seen_versions = set()
    mitm_dir = BASE_DIR / "data" / "apks"

    try:
        if mitm_dir.exists():
            for mitm_file in mitm_dir.glob("mapworld_*.apk"):
                match = re.search(r'mapworld_v(\d+\.\d+)_\d+\.apk', mitm_file.name)
                if match:
                    local_version = match.group(1)
                    if local_version not in seen_versions:
                        processed.append({
                            "version": local_version,
                            "filename": mitm_file.name,
                            "path": str(mitm_file)
                        })
                        seen_versions.add(local_version)
    except Exception as e:
        log(f"Error scanning local MITM files: {str(e)}", None, "ERROR")

    # Sort by version (descending)
    sorted_versions = sorted(
        processed,
        key=lambda x: [int(n) for n in x["version"].split(".")],
        reverse=True
    )

    return sorted_versions


def get_available_local_versions(apk_type: str = "all") -> Dict:
    """Get available PoGO versions from local APK directories only"""
    all_versions = []

    if apk_type in ("all", "google"):
        all_versions.extend(get_available_local_google_versions())
    if apk_type in ("all", "samsung"):
        all_versions.extend(get_available_samsung_versions())

    distinct_versions = sorted(
        all_versions,
        key=lambda x: [int(n) for n in x["version"].split(".")],
        reverse=True
    )

    return {
        "latest": distinct_versions[0] if distinct_versions else {},
        "previous": distinct_versions[1] if len(distinct_versions) > 1 else {}
    }

# APK Management with multiple sources
@ttl_cache(ttl=3600)
def get_available_versions(apk_type: str = "all") -> Dict:
    """
    Get available PoGO versions
    
    Args:
        apk_type: "google" for APKM, "samsung" for APK, "all" for both
    
    Returns:
        Dict with "latest" and "previous" versions
    """
    all_versions = []
    
    # Get Google versions if requested
    if apk_type in ("all", "google"):
        google_versions = get_available_google_versions()
        all_versions.extend(google_versions)
    
    # Get Samsung versions if requested
    if apk_type in ("all", "samsung"):
        samsung_versions = get_available_samsung_versions()
        all_versions.extend(samsung_versions)
    
    # Sort all versions together
    distinct_versions = sorted(
        all_versions,
        key=lambda x: [int(n) for n in x["version"].split(".")],
        reverse=True
    )

    if distinct_versions:
        latest_ver = distinct_versions[0]["version"]
        prev_ver = distinct_versions[1]["version"] if len(distinct_versions) > 1 else "N/A"
        type_info = f"[{apk_type}]" if apk_type != "all" else "[all]"
        log(f"Found versions {type_info} - Latest: {latest_ver}, Previous: {prev_ver}", None, "VERSION")
    else:
        log(f"No versions found for type: {apk_type}", None, "VERSION")

    return {
        "latest": distinct_versions[0] if distinct_versions else {},
        "previous": distinct_versions[1] if len(distinct_versions) > 1 else {}
    }

def download_apk(version_info: Dict) -> Path:
    try:
        log(f"Downloading {version_info['filename']}...", None, "UPDATE")
        response = httpx.get(version_info["url"], follow_redirects=True)
        
        # Determine target directory based on apk_type
        apk_type = version_info.get("apk_type", "google")
        if apk_type == "samsung":
            target_dir = S_APK_DIR
        else:
            target_dir = APK_DIR
        
        target_dir.mkdir(parents=True, exist_ok=True)
        target_path = target_dir / version_info["filename"]
        
        with open(target_path, "wb") as f:
            f.write(response.content)
        
        get_available_versions.cache_clear()
        log(f"Downloaded {version_info['version']} ({apk_type}), cache cleared", None, "UPDATE")
        
        return target_path
    except Exception as e:
        log(f"Download failed: {str(e)}", None, "ERROR")
        raise

def ensure_latest_apk_downloaded() -> Optional[str]:
    """
    Checks for and downloads the latest PoGo APK if not already present.

    This function is synchronous and does blocking network I/O (version
    check + potentially a full APK download), so callers must always invoke
    it via run_in_executor - never directly on the event loop. It used to
    call asyncio.create_task() internally, which only works on the event
    loop's own thread; it now just returns the newly-downloaded version (or
    None) so the async caller can schedule follow-up tasks itself.

    Returns:
        The version string if a new APK was downloaded, otherwise None.
    """
    APK_DIR.mkdir(parents=True, exist_ok=True)
    versions = get_available_versions("google")
    
    if not versions.get("latest"):
        log("No latest version information available", None, "VERSION")
        return None
        
    latest_version = versions["latest"]["version"]
    log(f"Latest available version: {latest_version}", None, "VERSION")
    
    target_file = APK_DIR / versions["latest"]["filename"]
    if not target_file.exists():
        log(f"New version {latest_version} not found locally, downloading", None, "UPDATE")
        download_apk(versions["latest"])
        return latest_version
    else:
        log(f"Latest version {latest_version} already downloaded", None, "UPDATE")
        return None

async def run_apk_check_and_notify():
    """
    Async-safe entry point for the APK freshness check. Runs the blocking
    ensure_latest_apk_downloaded() in a worker thread so it never stalls the
    event loop, then schedules the notification/UI-refresh follow-ups (which
    themselves need the event loop) if a new version was downloaded.
    """
    # Several tasks (startup check, PoGo update loop, scheduled check) call this
    # concurrently; without the lock they all see the APK missing, all download
    # it and all send an "Update Downloaded" notification.
    async with _apk_check_lock:
        loop = asyncio.get_event_loop()
        downloaded_version = await loop.run_in_executor(None, ensure_latest_apk_downloaded)
    if downloaded_version:
        asyncio.create_task(notify_update_downloaded("Pokemon GO", downloaded_version))
        asyncio.create_task(update_ui_with_new_version())


async def update_ui_with_new_version():
    """Updates all connected WebSocket clients with new version information"""
    try:
        await asyncio.sleep(1)
        
        get_available_versions.cache_clear()
        
        status_data = await get_status_data()
        
        latest = status_data.get("pogo_latest", "N/A")
        previous = status_data.get("pogo_previous", "N/A")
        log(f"Sending WebSocket update - Latest: {latest}, Previous: {previous}", None, "API")
        
        await ws_manager.broadcast(status_data)
        log("WebSocket update for new PoGo version sent", None, "API")
    except Exception as e:
        log(f"Error sending WebSocket update: {str(e)}", None, "ERROR")
        import traceback
        traceback.print_exc()

def unzip_apk(apk_path: Path, extract_dir: Path):
    try:
        extract_dir.mkdir(parents=True, exist_ok=True)
        
        if any(extract_dir.iterdir()):
            log(f"APK already extracted to {extract_dir}, skipping", None, "UPDATE")
            return
            
        log(f"Extracting {apk_path.name}", None, "UPDATE")
        with zipfile.ZipFile(apk_path, 'r') as zip_ref:
            zip_ref.extractall(extract_dir)
    except zipfile.BadZipFile:
        log(f"Invalid ZIP file: {apk_path.name}", None, "ERROR")
        shutil.rmtree(extract_dir)
        raise
    except Exception as e:
        log(f"Extraction error: {str(e)}", None, "ERROR")
        raise

def extract_pogo_version_from_apkm(apkm_path: Path) -> str:
    """Extracts the Pokemon GO version string from an .apkm file.
    The .apkm is a ZIP containing APK files. Finds base.apk (or the largest APK)
    and reads its AndroidManifest.xml to extract the version."""
    try:
        with zipfile.ZipFile(apkm_path, 'r') as apkm_zip:
            apk_entries = [f for f in apkm_zip.namelist() if f.endswith('.apk')]
            if not apk_entries:
                raise Exception("No .apk files found inside .apkm archive")

            target_apk = 'base.apk' if 'base.apk' in apk_entries else max(
                apk_entries, key=lambda f: apkm_zip.getinfo(f).file_size
            )
            apk_data = apkm_zip.read(target_apk)

        import io
        with zipfile.ZipFile(io.BytesIO(apk_data), 'r') as apk_zip:
            manifest_data = apk_zip.read('AndroidManifest.xml')

        if len(manifest_data) < 4 or manifest_data[:4] != b'\x03\x00\x08\x00':
            raise Exception("Not a valid Android Binary XML file")

        decoded = manifest_data.decode('utf-16le', errors='ignore')
        version_matches = re.findall(r'(\d+\.\d+\.\d+)', decoded)

        # Filter for plausible PoGO versions (0.xxx.x pattern)
        pogo_versions = [v for v in version_matches if v.startswith('0.') and int(v.split('.')[1]) >= 100]
        if pogo_versions:
            pogo_versions.sort(key=lambda x: [int(n) for n in x.split('.')], reverse=True)
            return pogo_versions[0]

        if version_matches:
            version_matches.sort(key=lambda x: [int(n) for n in x.split('.')], reverse=True)
            return version_matches[0]

        raise Exception("No valid version found in AndroidManifest.xml")

    except zipfile.BadZipFile:
        raise Exception("File is not a valid ZIP/APKM archive")
    except Exception as e:
        log(f"Version extraction from APKM failed: {e}", None, "ERROR")
        raise

# APK Installation Handler for both Google and Samsung
async def install_apk_for_device(device_id: str, apk_path: Path, apk_type: str = "google") -> bool:
    """
    Installs APK based on type - handles both Google (.apkm extracted) and Samsung (.apk direct)
    
    Args:
        device_id: Device identifier
        apk_path: Path to APK file (for Samsung) or extract directory (for Google)
        apk_type: "google" for .apkm (extracted folder), "samsung" for .apk (single file)
    
    Returns:
        bool: True if installation successful
    """
    try:
        device_id = format_device_id(device_id)
        
        if apk_type == "samsung":
            # Samsung: Direct .apk file installation
            if not apk_path.exists():
                log(f"Samsung APK not found: {apk_path}", device_id, "ERROR")
                return False
            
            log(f"Installing Samsung APK: {apk_path.name}", device_id, "UPDATE")
            result = adb_pool.execute_command(
                device_id,
                ["adb", "install", "-r", str(apk_path)]
            )
            
            if result.returncode != 0:
                log(f"Samsung APK installation failed: {result.stderr}", device_id, "ERROR")
                return False
            
            log("Samsung APK installed successfully", device_id, "UPDATE")
            return True
        
        else:
            # Google: Extracted .apkm folder installation
            if not apk_path.exists():
                log(f"Google extract directory not found: {apk_path}", device_id, "ERROR")
                return False
            
            # Find all APK files in the extract directory
            apk_files = list(apk_path.glob("*.apk"))
            if not apk_files:
                log(f"No APK files found in {apk_path}", device_id, "ERROR")
                return False
            
            log(f"Installing {len(apk_files)} Google APK(s) from {apk_path.name}", device_id, "UPDATE")
            
            if len(apk_files) == 1:
                # Single APK
                result = adb_pool.execute_command(
                    device_id,
                    ["adb", "install", "-r", str(apk_files[0])]
                )
            else:
                # Multiple APKs (split APK)
                cmd = ["adb", "-s", device_id, "install-multiple", "-r"]
                cmd.extend([str(f) for f in apk_files])
                result = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
            
            if result.returncode != 0:
                log(f"Google APK installation failed: {result.stderr}", device_id, "ERROR")
                return False
            
            log("Google APK installed successfully", device_id, "UPDATE")
            return True
            
    except Exception as e:
        log(f"APK installation error: {str(e)}", device_id, "ERROR")
        return False

# Timeout for a full PoGo APK install (single or split); the APK is ~150 MB
APK_INSTALL_TIMEOUT = 300

# Install output that means the device ran out of space. Android/adb report it
# in different ways depending on version and install mode (streamed, session).
_STORAGE_ERROR_PATTERNS = (
    "insufficient_storage",
    "not enough space",
    "no space left",
    "failed to allocate",
    "enospc",
)

def _is_storage_error(output: str) -> bool:
    lowered = output.lower()
    return any(pattern in lowered for pattern in _STORAGE_ERROR_PATTERNS)

# Optimized APK Installation
async def optimized_apk_installation(device_id: str, apk_files: list) -> tuple[bool, str]:
    """
    Optimized APK installation with improved error detection.
    
    Args:
        device_id: Device identifier
        apk_files: List of APK files to install
        
    Returns:
        tuple: (success, error_message)
    """
    device_id = format_device_id(device_id)
    
    try:
        log("Starting APK installation", device_id, "UPDATE")
        
        if not adb_pool.ensure_connected(device_id):
            return False, "Cannot connect to device"
            
        # Single APK case - direct install
        if len(apk_files) == 1:
            log(f"Installing single APK: {apk_files[0].name}", device_id, "UPDATE")
            result = adb_pool.execute_command(
                device_id,
                ["adb", "install", "-r", str(apk_files[0])],
                timeout=APK_INSTALL_TIMEOUT
            )
            
            if result.returncode != 0:
                # adb writes "Failure [...]" to stdout or stderr depending on version
                error_msg = f"{result.stderr}\n{result.stdout}".strip()
                
                # Detect specific error types
                if _is_storage_error(error_msg):
                    log("Insufficient storage for APK installation", device_id, "ERROR")
                    return False, "INSUFFICIENT_STORAGE"
                elif "INSTALL_FAILED_ALREADY_EXISTS" in error_msg:
                    return False, "ALREADY_EXISTS"
                elif "INSTALL_FAILED_VERSION_DOWNGRADE" in error_msg:
                    return False, "VERSION_DOWNGRADE"
                else:
                    log(f"APK installation failed: {error_msg}", device_id, "ERROR")
                    return False, f"INSTALLATION_ERROR: {error_msg}"
                    
            log("APK installed successfully", device_id, "UPDATE")
            return True, "SUCCESS"
            
        # Multiple APK case
        log(f"Installing multiple APKs: {len(apk_files)} files", device_id, "UPDATE")
        cmd = ["adb", "-s", device_id, "install-multiple", "-r"]
        cmd.extend([str(f) for f in apk_files])
        
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=APK_INSTALL_TIMEOUT)
        
        if result.returncode != 0:
            # adb writes "Failure [...]" to stdout or stderr depending on version
            error_msg = f"{result.stderr}\n{result.stdout}".strip()
            
            # Also detect specific error types for multiple APKs
            if _is_storage_error(error_msg):
                log("Insufficient storage for APK installation", device_id, "ERROR")
                return False, "INSUFFICIENT_STORAGE"
            else:
                log(f"Multiple APK installation failed: {error_msg}", device_id, "ERROR")
                return False, f"INSTALLATION_ERROR: {error_msg}"
                
        log("Multiple APKs installed successfully", device_id, "UPDATE")
        return True, "SUCCESS"
            
    except subprocess.TimeoutExpired:
        log(f"APK installation timed out after {APK_INSTALL_TIMEOUT} seconds", device_id, "ERROR")
        return False, f"TIMEOUT: installation timed out after {APK_INSTALL_TIMEOUT} seconds"
    except Exception as e:
        log(f"APK installation error: {str(e)}", device_id, "ERROR")
        return False, f"EXCEPTION: {str(e)}"

async def clear_app_cache(device_id: str) -> bool:
    """
    Clears Pokemon GO app cache to free up storage space.
    
    Args:
        device_id: Device identifier
        
    Returns:
        bool: True if cache clearing was successful
    """
    device_id = format_device_id(device_id)
    
    try:
        log("Clearing Pokemon GO cache", device_id, "UPDATE")

        if not adb_pool.ensure_connected(device_id):
            log("Cannot connect for cache clearing", device_id, "ERROR")
            return False
        
        # Clear app data and cache
        pogo_package = get_device_package_name(device_id)
        clear_cmd = f"pm clear {pogo_package}"
        result = adb_pool.execute_command(
            device_id,
            ["adb", "shell", clear_cmd]
        )
        
        if "Success" in result.stdout:
            log("Successfully cleared Pokemon GO cache", device_id, "UPDATE")
            return True
        else:
            log(f"Failed to clear Pokemon GO cache: {result.stderr}", device_id, "ERROR")
            return False
            
    except Exception as e:
        log(f"Error clearing cache: {str(e)}", device_id, "ERROR")
        return False
    
async def uninstall_pogo(device_id: str) -> bool:
    """
    Uninstalls Pokemon GO to free up storage for new installation.
    
    Args:
        device_id: Device identifier
        
    Returns:
        bool: True if uninstallation was successful
    """
    device_id = format_device_id(device_id)
    
    try:
        log("Uninstalling Pokemon GO", device_id, "UPDATE")

        if not adb_pool.ensure_connected(device_id):
            log("Cannot connect for uninstallation", device_id, "ERROR")
            return False
        
        # Uninstall the app
        pogo_package = get_device_package_name(device_id)
        uninstall_cmd = f"pm uninstall {pogo_package}"
        result = adb_pool.execute_command(
            device_id,
            ["adb", "shell", uninstall_cmd]
        )
        
        if "Success" in result.stdout:
            log("Successfully uninstalled Pokemon GO", device_id, "UPDATE")
            return True
        else:
            log(f"Failed to uninstall Pokemon GO: {result.stderr}", device_id, "ERROR")
            return False
            
    except Exception as e:
        log(f"Error uninstalling app: {str(e)}", device_id, "ERROR")
        return False

async def reclaim_storage(device_id: str) -> bool:
    """Reclaims storage after uninstall by trimming caches and filesystem."""
    device_id = format_device_id(device_id)
    try:
        log("Reclaiming storage via trim-caches and fstrim", device_id, "UPDATE")

        if not adb_pool.ensure_connected(device_id):
            log("Cannot connect for storage reclaim", device_id, "ERROR")
            return False

        # Trim package manager caches (free up to 1GB)
        adb_pool.execute_command(device_id, ["adb", "shell", "pm trim-caches 1073741824"])

        # Filesystem TRIM to reclaim deleted blocks on flash storage
        adb_pool.execute_command(device_id, ["adb", "shell", "sm fstrim"])

        # Brief wait for operations to complete
        await asyncio.sleep(5)

        log("Storage reclaim completed", device_id, "UPDATE")
        return True
    except Exception as e:
        log(f"Error reclaiming storage: {str(e)}", device_id, "ERROR")
        return False

async def reboot_and_wait(device_id: str) -> bool:
    """Reboots device (storage reclaim, module installation), waits for reconnect and boot completion."""
    device_id = format_device_id(device_id)
    try:
        log("Rebooting device", device_id, "UPDATE")
        adb_pool.execute_command(device_id, ["adb", "reboot"])

        # Invalidate ADB connection cache so ensure_connected actually checks
        with adb_pool.connection_lock:
            adb_pool.connected_devices.discard(device_id)
            adb_pool.last_command_time.pop(device_id, None)

        # Wait for device to come back online (max 5 minutes)
        for i in range(30):
            await asyncio.sleep(10)
            try:
                if adb_pool.ensure_connected(device_id):
                    log("Device back online after reboot, waiting for boot completion", device_id, "UPDATE")
                    for _ in range(24):  # max 120s
                        try:
                            result = adb_pool.execute_command(
                                device_id,
                                ["adb", "shell", "getprop", "sys.boot_completed"],
                                timeout=5
                            )
                            if result.stdout.strip() == "1":
                                log("Device boot completed", device_id, "UPDATE")
                                await asyncio.sleep(5)
                                return True
                        except Exception:
                            pass
                        await asyncio.sleep(5)
                    log("Boot completion not confirmed, proceeding anyway", device_id, "UPDATE")
                    return True
            except Exception:
                continue

        log("Device did not come back online after reboot", device_id, "ERROR")
        return False
    except Exception as e:
        log(f"Error during reboot: {str(e)}", device_id, "ERROR")
        return False

async def optimized_perform_installation(device_ip: str, apk_path: Path, apk_type: str = "google") -> bool:
    """
    Runs a PoGo installation on a device, refusing to start a second one while
    an installation is already running on the same device (e.g. the automatic
    update loop overlapping with a manual or Discord-triggered update).
    """
    install_key = format_device_id(device_ip)
    if install_key in _pogo_installs_running:
        log("PoGo installation already running on this device, skipping duplicate request", device_ip, "UPDATE")
        return False
    _pogo_installs_running.add(install_key)
    try:
        return await _optimized_perform_installation_impl(device_ip, apk_path, apk_type)
    finally:
        _pogo_installs_running.discard(install_key)


async def _optimized_perform_installation_impl(device_ip: str, apk_path: Path, apk_type: str = "google") -> bool:
    """
    Optimized version of the full installation process with
    staged approach for handling storage issues.
    
    Args:
        device_ip: Device identifier
        apk_path: Directory containing extracted APK files (Google) or path to .apk file (Samsung)
        apk_type: "google" for .apkm (extracted folder), "samsung" for .apk (single file)
        
    Returns:
        bool: True if the complete process was successful
    """
    try:
        # Mark device as in update
        mark_device_in_update(device_ip, "pogo")
        update_progress(10)

        # Broadcast immediately so UI shows spinner
        status_data = await get_status_data()
        await ws_manager.broadcast(status_data)

        device_details = get_device_details(device_ip)
        device_name = device_details.get("display_name", device_ip.split(":")[0])

        # Wait for device to be online before attempting installation (max 3 minutes)
        device_ip_formatted = format_device_id(device_ip)
        if not adb_pool.ensure_connected(device_ip_formatted):
            log("Device not online, waiting for it to come online before installation", device_ip, "UPDATE")
            device_online = False
            for i in range(18):  # max 3 minutes (18 * 10s)
                await asyncio.sleep(10)
                try:
                    if adb_pool.ensure_connected(device_ip_formatted):
                        log(f"Device came online after {(i + 1) * 10}s", device_ip, "UPDATE")
                        device_online = True
                        break
                except Exception:
                    continue
            if not device_online:
                log("Device did not come online within 3 minutes, aborting installation", device_ip, "ERROR")
                await notify_update_failed(device_name, device_ip, "Pokemon GO", "device offline, installation aborted")
                clear_device_update_status(device_ip)
                return False

        # Validate APK path based on type
        if apk_type == "samsung":
            # Samsung: direct .apk file
            if not apk_path.exists() or not apk_path.is_file():
                log(f"Samsung APK file not found: {apk_path}", device_ip, "ERROR")
                clear_device_update_status(device_ip)
                return False
        else:
            # Google: extracted folder
            if not apk_path.exists() or not apk_path.is_dir():
                log(f"Google extract directory not found: {apk_path}", device_ip, "ERROR")
                clear_device_update_status(device_ip)
                return False
            
            apk_files = list(apk_path.glob("*.apk"))
            if not apk_files:
                log(f"No APK files found in {apk_path}", device_ip, "ERROR")
                clear_device_update_status(device_ip)
                return False
            
        update_progress(20)
        
        # Extract version from path
        version = apk_path.stem if apk_type == "samsung" else apk_path.name
        
        # Get APK files for Google type
        apk_files = list(apk_path.glob("*.apk")) if apk_type == "google" else [apk_path]
        
        # Try installation with progressive recovery strategies
        strategies = [
            ("normal", None, 60),
            ("cache_clear", clear_app_cache, 50),
            ("uninstall_reinstall", uninstall_pogo, 55),
            ("storage_reclaim", reclaim_storage, 55),
            ("reboot_reinstall", reboot_and_wait, 55)
        ]
        
        installation_success = False
        error_msg = ""
        
        for strategy_name, recovery_action, progress_target in strategies:
            log(f"Attempting {strategy_name} installation ({apk_type})", device_ip, "UPDATE")
            
            # Execute recovery action if needed
            if recovery_action:
                if strategy_name == "cache_clear":
                    await notify_event(f"{device_name} — clearing cache, retrying install",
                                       f"PoGo install failed on {device_name}, clearing cache and retrying",
                                       "Install Recovery", DISCORD_COLOR_ORANGE)
                    update_progress(30)
                    recovery_success = await recovery_action(device_ip)
                    update_progress(40)
                elif strategy_name == "uninstall_reinstall":
                    await notify_event(f"{device_name} — uninstalling & reinstalling PoGo",
                                       f"PoGo install failed on {device_name}, uninstalling and reinstalling",
                                       "Install Recovery", DISCORD_COLOR_ORANGE)
                    update_progress(40)
                    recovery_success = await recovery_action(device_ip)
                    update_progress(45)
                elif strategy_name == "storage_reclaim":
                    await notify_event(f"{device_name} — reclaiming storage",
                                       f"PoGo install failed on {device_name}, reclaiming storage",
                                       "Install Recovery", DISCORD_COLOR_ORANGE)
                    update_progress(40)
                    recovery_success = await recovery_action(device_ip)
                    update_progress(50)
                elif strategy_name == "reboot_reinstall":
                    await notify_device_reboot(device_name, device_ip, "PoGo install recovery")
                    update_progress(40)
                    recovery_success = await recovery_action(device_ip)
                    update_progress(50)

                if not recovery_success:
                    log(f"Recovery action {strategy_name} failed", device_ip, "ERROR")
                    continue
            
            # Try installation using the appropriate method
            if apk_type == "samsung":
                # Samsung: single .apk, same install path (and error classification,
                # so the recovery strategies apply) as a single Google APK
                installation_success, error_msg = await optimized_apk_installation(device_ip, [apk_path])
            else:
                # Google: use existing optimized_apk_installation
                installation_success, error_msg = await optimized_apk_installation(device_ip, apk_files)
            
            update_progress(progress_target)
            
            if installation_success:
                log(f"{strategy_name.title()} installation successful", device_ip, "UPDATE")
                break
            elif error_msg.startswith("TIMEOUT:") or "timed out" in error_msg.lower():
                # ADB command timed out - device is stuck, continue to next strategy (reboot)
                log(f"Installation timed out, trying next recovery strategy: {error_msg}", device_ip, "UPDATE")
                device_ip_formatted = format_device_id(device_ip)
                with adb_pool.connection_lock:
                    adb_pool.connected_devices.discard(device_ip_formatted)
                    adb_pool.last_command_time.pop(device_ip_formatted, None)
                continue
            elif "offline" in error_msg.lower() or "not connected" in error_msg.lower() or "Cannot connect" in error_msg:
                # Device connectivity error - wait and retry with next strategy
                log(f"Device appears offline, waiting before next attempt: {error_msg}", device_ip, "UPDATE")
                await asyncio.sleep(15)
                # Invalidate ADB cache so next attempt does a real check
                device_ip_formatted = format_device_id(device_ip)
                with adb_pool.connection_lock:
                    adb_pool.connected_devices.discard(device_ip_formatted)
                    adb_pool.last_command_time.pop(device_ip_formatted, None)
                continue
            elif error_msg != "INSUFFICIENT_STORAGE":
                # Non-storage error, don't continue with other strategies
                log(f"Installation failed with non-storage error: {error_msg}", device_ip, "ERROR")
                break
        
        # Handle final failure
        if not installation_success:
            await notify_update_failed(device_name, device_ip, "Pokemon GO", f"all install strategies failed ({error_msg})")
            clear_device_update_status(device_ip)
            return False
        
        # Proceed with starting the app if any stage succeeded
        if installation_success:
            # Determine if app control is enabled
            config = load_config()
            device = next((d for d in config["devices"] if d["ip"] == device_ip), None)
            control_enabled = device and device.get("control_enabled", False)
            
            update_progress(70)
            
            # Start app
            log(f"Starting app after update (Control: {control_enabled})", device_ip, "UPDATE")
            start_result = await optimized_app_start(device_ip, control_enabled)
            
            if start_result:
                log("App started after update", device_ip, "UPDATE")
                # Send success notification
                await notify_update_installed(device_name, device_ip, "Pokemon GO", version)
                # The status monitor skips devices while they update, so it never sees
                # the drop/return: announce "Device Online" once the API reports it alive
                asyncio.create_task(watch_back_online(device_ip, device_name))
            else:
                log("Failed to start app after update", device_ip, "ERROR")
                await notify_event(f"PoGo {version} installed on {device_name} but app failed to start",
                                   f"Pokemon GO {version} installed on {device_name} but the app failed to start",
                                   "App Start Failed", DISCORD_COLOR_RED)
                
            update_progress(90)

            # Clear update status BEFORE refreshing version info,
            # otherwise get_version_info() skips refresh for devices marked as in_update
            clear_device_update_status(device_ip)

            # Clear caches and refresh version
            device_status_cache.clear()
            version_manager.mark_for_refresh(device_ip)

            update_progress(100)

            # Update UI
            status_data = await get_status_data()
            await ws_manager.broadcast(status_data)

            await asyncio.sleep(2)
            return start_result

        # This point should not be reached if everything worked correctly
        clear_device_update_status(device_ip)
        return False
            
    except Exception as e:
        log(f"Installation process error: {str(e)}", device_ip, "ERROR")
        # Notify of general errors
        try:
            device_details = get_device_details(device_ip)
            device_name = device_details.get("display_name", device_ip.split(":")[0])
            await notify_update_failed(device_name, device_ip, "Pokemon GO", str(e))
        except:
            pass
        return False
    finally:
        # Always clear update status
        clear_device_update_status(device_ip)

async def run_device_setup(setup_id: str, device_id: str, start_step: str = "adb_connect"):
    """Runs the device setup pipeline after adding a new device."""
    task = device_setup_tasks[setup_id]

    steps = ["adb_connect", "version_check", "pogo_setup", "mapworld_setup", "done"]
    step_labels = {
        "adb_connect": "Checking ADB connection...",
        "version_check": "Reading installed versions...",
        "pogo_setup": "Checking Pokemon GO...",
        "mapworld_setup": "Checking MapWorld...",
        "done": "Setup complete"
    }

    start_index = steps.index(start_step) if start_step in steps else 0
    loop = asyncio.get_event_loop()

    try:
        # --- Step: adb_connect ---
        if start_index <= 0:
            task.update({"step": "adb_connect", "step_label": step_labels["adb_connect"], "progress": 5})

            # Clear TTL cache for this device so we get a fresh check
            check_adb_connection.cache_clear()

            is_connected, error_msg = await loop.run_in_executor(None, check_adb_connection, device_id)

            if not is_connected:
                if "authenticat" in (error_msg or "").lower() or "unauthorized" in (error_msg or "").lower():
                    task.update({"progress": 10, "needs_auth": True, "step_label": "ADB authorization required"})
                    return  # Pipeline paused, waiting for auth retry
                else:
                    task.update({"progress": 10, "error": f"ADB connection failed: {error_msg}", "completed": True})
                    return

            task.update({"progress": 15})

        # --- Step: version_check ---
        if start_index <= 1:
            task.update({"step": "version_check", "step_label": step_labels["version_check"], "progress": 20})

            try:
                version_info = await loop.run_in_executor(
                    None, version_manager.get_version_info, device_id, True
                )
                pogo_installed = version_info.get("pogo_version", "N/A") if version_info else "N/A"
                mitm_installed = version_info.get("mitm_version", "N/A") if version_info else "N/A"
            except Exception as e:
                log(f"Version check error during setup: {e}", device_id, "ERROR")
                pogo_installed = "N/A"
                mitm_installed = "N/A"

            task["results"]["installed_pogo"] = pogo_installed
            task["results"]["installed_mitm"] = mitm_installed
            task.update({"progress": 30})

        # --- Step: pogo_setup ---
        if start_index <= 2:
            task.update({"step": "pogo_setup", "step_label": step_labels["pogo_setup"], "progress": 35})

            try:
                # Get available versions of the PoGo type this device uses
                task.update({"step_label": "Fetching available PoGo versions..."})
                pogo_package = await loop.run_in_executor(None, get_device_package_name, device_id)
                apk_type = pogo_type_of_package(pogo_package)
                versions = await loop.run_in_executor(None, get_available_versions, apk_type)
                latest_info = versions.get("latest", {})

                if not latest_info:
                    task["results"]["pogo"] = (
                        "No Samsung APK uploaded" if apk_type == "samsung"
                        else "Could not fetch version info from mirror"
                    )
                else:
                    latest_version = latest_info.get("version", "N/A")
                    pogo_installed = task["results"].get("installed_pogo", "N/A")

                    if pogo_installed == latest_version:
                        task["results"]["pogo"] = f"Already up to date (v{pogo_installed})"
                    else:
                        if apk_type == "samsung":
                            # Local single .apk, nothing to download or extract
                            install_path = S_APK_DIR / latest_info["filename"]
                        else:
                            # Need to download/install
                            target_file = APK_DIR / latest_info["filename"]
                            if not target_file.exists():
                                task.update({"step_label": f"Downloading PoGo v{latest_version}...", "progress": 40})
                                APK_DIR.mkdir(parents=True, exist_ok=True)
                                await loop.run_in_executor(None, download_apk, latest_info)

                            task.update({"step_label": f"Extracting PoGo v{latest_version}...", "progress": 50})
                            install_path = EXTRACT_DIR / latest_version
                            await loop.run_in_executor(None, unzip_apk, target_file, install_path)

                        task.update({"step_label": f"Installing PoGo v{latest_version}...", "progress": 55})
                        install_success = await optimized_perform_installation(device_id, install_path, apk_type)

                        if install_success:
                            task["results"]["pogo"] = f"Installed v{latest_version}"
                        else:
                            task["results"]["pogo"] = f"Installation failed for v{latest_version}"

            except Exception as e:
                log(f"PoGo setup error during device setup: {e}", device_id, "ERROR")
                task["results"]["pogo"] = f"Error: {str(e)}"

            task.update({"progress": 70})

        # --- Step: mapworld_setup ---
        if start_index <= 3:
            task.update({"step": "mapworld_setup", "step_label": step_labels["mapworld_setup"], "progress": 72})

            try:
                updater = MapWorldUpdater()
                current_apk = updater.get_current_apk_path()

                if not current_apk or not current_apk.exists():
                    # Need to download MapWorld first
                    task.update({"step_label": "Downloading MapWorld...", "progress": 75})
                    dl_success, dl_path = await updater.download_mapworld()

                    if not dl_success:
                        task["results"]["mapworld"] = "Download failed"
                    else:
                        task.update({"step_label": "Installing MapWorld...", "progress": 85})
                        install_success = await updater.install_mapworld(device_id, force_install=True)
                        if install_success:
                            task["results"]["mapworld"] = "Installed successfully"
                        else:
                            task["results"]["mapworld"] = "Installation failed"
                else:
                    # APK exists, check if device needs it
                    task.update({"step_label": "Checking MapWorld version...", "progress": 78})
                    version_name, _ = updater.extract_apk_version(current_apk)
                    should_update, reason = await updater.should_update_device(device_id, version_name)

                    if not should_update:
                        task["results"]["mapworld"] = f"Already up to date (v{version_name})"
                    else:
                        task.update({"step_label": f"Installing MapWorld v{version_name}...", "progress": 85})
                        install_success = await updater.install_mapworld(device_id, force_install=True)
                        if install_success:
                            task["results"]["mapworld"] = f"Installed v{version_name}"
                        else:
                            task["results"]["mapworld"] = "Installation failed"

            except Exception as e:
                log(f"MapWorld setup error during device setup: {e}", device_id, "ERROR")
                task["results"]["mapworld"] = f"Error: {str(e)}"

            task.update({"progress": 95})

        # --- Step: done ---
        task.update({
            "step": "done",
            "step_label": step_labels["done"],
            "progress": 100,
            "completed": True
        })
        version_manager.mark_for_refresh(device_id)

    except Exception as e:
        log(f"Device setup pipeline error: {e}", device_id, "ERROR")
        task.update({"error": f"Unexpected error: {str(e)}", "completed": True})


async def run_device_setup_from_step(setup_id: str, device_id: str, start_step: str):
    """Wrapper to restart setup pipeline from a specific step (used for auth retry)."""
    await run_device_setup(setup_id, device_id, start_step=start_step)


# Optimized PoGO Auto-Update Task
async def optimized_pogo_update_task():
    """Automatic PoGO update check and installation on devices with reduced version queries"""
    import random
    
    while True:
        try:
            config = load_config()
            
            log("Checking for PoGO updates...", None, "UPDATE")
            
            # Get versions and download latest version
            get_available_versions.cache_clear()
            versions = get_available_versions("google")
            
            if not versions.get("latest"):
                log("No valid PoGO version available, skipping check", None, "UPDATE")
                await asyncio.sleep(3 * 3600)
                continue
                
            latest_version = versions["latest"]["version"]
            log(f"Latest available PoGO version: {latest_version}", None, "VERSION")
            
            # Always download latest version (offloaded, see run_apk_check_and_notify)
            await run_apk_check_and_notify()
            
            # Check if auto updates are enabled
            if not config.get("pogo_auto_update_enabled", True):
                log("PoGO auto-update disabled, updates downloaded but not installed", None, "UPDATE")
                await asyncio.sleep(3 * 3600)
                continue
            
            # Prepare APK
            apk_file = APK_DIR / versions["latest"]["filename"]
            version_extract_dir = EXTRACT_DIR / latest_version
            unzip_apk(apk_file, version_extract_dir)
            
            # Get config device IPs for filtering
            config_device_ips = {dev["ip"] for dev in config.get("devices", [])}
            
            # Find devices needing update - OPTIMIZED: Uses VersionManager
            # Runs in a worker thread: this call is blocking and serial (one
            # ADB connection check per device, by design, to avoid hammering
            # ADB/risking bans) and can take a long time for large fleets.
            # Running it inline on the event loop would freeze all other
            # requests and WebSocket updates for the whole duration.
            loop = asyncio.get_event_loop()
            devices_to_update = await loop.run_in_executor(
                None, version_manager.get_devices_needing_pogo_update, latest_version
            )
            
            # Filter devices not in config
            devices_to_update = [dev for dev in devices_to_update if dev in config_device_ips]
            
            update_count = len(devices_to_update)
            if update_count > 0:
                log(f"Installing PoGO {latest_version} on {update_count} devices", None, "UPDATE")
                
                # Process each device
                for device_id in devices_to_update:
                    await optimized_perform_installation(device_id, version_extract_dir)
                    # Mark device for version refresh
                    version_manager.mark_for_refresh(device_id)
                
                log("PoGO automatic update complete", None, "UPDATE")
                
                status_data = await get_status_data()
                await ws_manager.broadcast(status_data)
            else:
                log("All devices already have latest version, no updates needed", None, "UPDATE")
            
        except Exception as e:
            log(f"PoGO Auto-Update Error: {str(e)}", None, "ERROR")
            import traceback
            traceback.print_exc()
            
        await asyncio.sleep(3 * 3600)

@dataclass
class MapWorldConfig:
    download_path: str = VPS_MAPWORLD_PATH  # on the server chosen by the VPS selection
    apk_dir: Path = BASE_DIR / "data" / "apks"
    apk_base_name: str = "mapworld"
    package_name: str = "com.github.furtif.furtifformaps"  # Adjust to actual MapWorld package
    cache_file: Path = BASE_DIR / "data" / "mapworld_metadata_cache"
    etag_file: Path = BASE_DIR / "data" / "mapworld_last_etag"
    check_interval_hours: int = 1
    download_timeout: int = 300
    metadata_timeout: int = 10
    max_retries: int = 3
    cache_ttl_minutes: int = 30
    keep_previous_versions: int = 3  # Number of previous versions to keep


class MapWorldUpdater:
    """Optimized class for MapWorld updates with version management and better error handling"""
    
    def __init__(self, config: MapWorldConfig = None):
        self.config = config or MapWorldConfig()
        self._metadata_cache = {}
        self._cache_timestamp = 0
        
        # Ensure APK directory exists
        self.config.apk_dir.mkdir(parents=True, exist_ok=True)
    
    def extract_apk_version(self, apk_path: Path, debug: bool = False) -> Tuple[str, str]:
        """Extracts version name and code from APK using Android Binary XML UTF-16 parsing"""
    
        try:
            with zipfile.ZipFile(apk_path, 'r') as zip_file:
                manifest_data = zip_file.read('AndroidManifest.xml')
            
                if debug:
                    log(f"DEBUG: AndroidManifest.xml size: {len(manifest_data)} bytes", None, "INFO")
            
                # Check for Android Binary XML magic bytes
                if len(manifest_data) < 4 or manifest_data[:4] != b'\x03\x00\x08\x00':
                    raise Exception("Not a valid Android Binary XML file")
            
                if debug:
                    log("DEBUG: Detected Android Binary XML format", None, "INFO")
            
                # UTF-16LE decoding (proven method from debugger)
                try:
                    decoded = manifest_data.decode('utf-16le', errors='ignore')
                    version_matches = re.findall(r'(\d+\.\d+(?:\.\d+)?)', decoded)
                
                    if debug:
                        log(f"DEBUG: UTF-16LE found versions: {version_matches}", None, "INFO")
                
                    # Filter for valid versions and select the best one
                    valid_versions = [v for v in version_matches if self._is_valid_version(v)]
                
                    if valid_versions:
                        # Remove duplicates and sort by version number (highest first)
                        unique_versions = list(set(valid_versions))
                        unique_versions.sort(key=lambda x: [int(p) for p in x.split('.')], reverse=True)
                    
                        best_version = unique_versions[0]
                        if debug:
                            log(f"DEBUG: Selected version {best_version} from UTF-16LE decoding", None, "INFO")
                    
                        return best_version, "0"
                
                except Exception as e:
                    if debug:
                        log(f"DEBUG: UTF-16LE decoding failed: {e}", None, "DEBUG")
                    raise Exception("UTF-16LE decoding failed")
        
            # If we get here, the method failed
            raise Exception("No valid version found in AndroidManifest.xml")
        
        except Exception as e:
            log(f"Version extraction failed for {apk_path}: {e}", None, "ERROR")
            return "unknown", "0"

    def _is_valid_version(self, version: str) -> bool:
        """Checks if a version number makes sense - extended validation"""
        try:
            # Basic validation
            if not version or len(version.split('.')) > 4:
                return False
            
            # Check if it has numeric parts
            parts = version.split('.')
            for part in parts:
                if not part.isdigit():
                    return False
                if int(part) > 999:  # Unrealistic version number
                    return False
            
            # Special validation for modern apps
            if len(parts) >= 2:
                major, minor = int(parts[0]), int(parts[1])
                
                # Modern MapWorld versions should be >= 2.0
                # 1.x versions are probably wrong
                if major == 1 and minor <= 20:
                    log(f"Rejecting suspicious version {version} (likely too old)", None, "DEBUG")
                    return False
                
                # Realistic version ranges
                if 0 <= major <= 10 and 0 <= minor <= 99:
                    return True
            
            return False
        except:
            return False
    
    def get_versioned_filename(self, version_name: str, version_code: str) -> str:
        """Generates versioned filename"""
        # Clean version name for filename
        clean_version = "".join(c for c in version_name if c.isalnum() or c in ".-_")
        return f"{self.config.apk_base_name}_v{clean_version}_{version_code}.apk"
    
    def get_current_apk_path(self) -> Optional[Path]:
        """Finds the most current APK file"""
        apk_files = list(self.config.apk_dir.glob(f"{self.config.apk_base_name}_v*.apk"))
        if not apk_files:
            return None
        
        # Sort by modification date (newest first)
        apk_files.sort(key=lambda x: x.stat().st_mtime, reverse=True)
        return apk_files[0]
    
    def get_all_apk_versions(self) -> list[Tuple[Path, str, str]]:
        """Returns all available APK versions, sorted by date"""
        apk_files = list(self.config.apk_dir.glob(f"{self.config.apk_base_name}_v*.apk"))
        versions = []
        
        for apk_path in apk_files:
            try:
                version_name, version_code = self.extract_apk_version(apk_path)
                versions.append((apk_path, version_name, version_code))
            except Exception as e:
                log(f"Could not read version from {apk_path}: {e}", None, "WARNING")
        
        # Sort by modification date (newest first)
        versions.sort(key=lambda x: x[0].stat().st_mtime, reverse=True)
        return versions
    
    def cleanup_old_versions(self):
        """Removes old APK versions, keeps only the newest ones"""
        versions = self.get_all_apk_versions()
        
        if len(versions) <= self.config.keep_previous_versions + 1:
            return  # Nothing to clean up
        
        # Keep the newest (keep_previous_versions + 1) versions
        to_keep = versions[:self.config.keep_previous_versions + 1]
        to_remove = versions[self.config.keep_previous_versions + 1:]
        
        for apk_path, version_name, version_code in to_remove:
            try:
                apk_path.unlink()
                log(f"Removed old version: {apk_path.name} (v{version_name})", None, "INFO")
            except Exception as e:
                log(f"Error removing old APK {apk_path}: {e}", None, "ERROR")
    
    def backup_current_version(self) -> Optional[Path]:
        """Creates backup of current version before downloading new one"""
        current_apk = self.get_current_apk_path()
        if not current_apk or not current_apk.exists():
            return None
        
        try:
            # Create backup with _backup suffix
            backup_name = current_apk.stem + "_backup" + current_apk.suffix
            backup_path = current_apk.parent / backup_name
            
            shutil.copy2(current_apk, backup_path)
            log(f"Created backup: {backup_path.name}", None, "INFO")
            return backup_path
        except Exception as e:
            log(f"Error creating backup: {e}", None, "ERROR")
            return None

    @staticmethod
    def _response_metadata(response: httpx.Response) -> Dict:
        """File metadata from the response headers, with the server it came from"""
        return {
            "server": response.url.host,
            "last_modified": response.headers.get("last-modified", ""),
            "content_length": response.headers.get("content-length", ""),
            "etag": response.headers.get("etag", "").strip('"')
        }

    async def get_remote_metadata(self) -> Dict:
        """Cached metadata retrieval with exponential backoff"""
        now = datetime.datetime.now().timestamp()
        cache_valid_until = self._cache_timestamp + (self.config.cache_ttl_minutes * 60)
        
        # Return cached data if still valid
        if (self._metadata_cache and now < cache_valid_until
                and self._metadata_cache.get("server") == get_active_vps()):
            log("Using cached metadata", None, "DEBUG")
            return self._metadata_cache
        
        for attempt in range(self.config.max_retries):
            try:
                response = await vps_request(
                    "HEAD", self.config.download_path, expect="file",
                    timeout=self.config.metadata_timeout
                )

                if response.status_code == 200:
                    metadata = self._response_metadata(response)

                    # Cache successful result
                    self._metadata_cache = metadata
                    self._cache_timestamp = now
                    log(f"Successfully retrieved and cached metadata from {metadata['server']}", None, "INFO")
                    return metadata
                else:
                    log(f"HTTP {response.status_code} when fetching metadata", None, "WARNING")

            except httpx.TimeoutException:
                log(f"Timeout on attempt {attempt + 1}/{self.config.max_retries}", None, "WARNING")
            except httpx.RequestError as e:
                log(f"Request error on attempt {attempt + 1}: {e}", None, "ERROR")
            except Exception as e:
                log(f"Unexpected error on attempt {attempt + 1}: {e}", None, "ERROR")
            
            if attempt < self.config.max_retries - 1:
                wait_time = 2 ** attempt  # Exponential backoff
                log(f"Retrying in {wait_time} seconds...", None, "INFO")
                await asyncio.sleep(wait_time)
        
        log("Failed to retrieve metadata after all retries", None, "ERROR")
        return {}

    def _parse_last_modified(self, last_modified_str: str) -> Optional[float]:
        """Robust parsing of Last-Modified header"""
        if not last_modified_str:
            return None
            
        # Support various date formats
        formats = [
            "%a, %d %b %Y %H:%M:%S %Z",
            "%a, %d %b %Y %H:%M:%S GMT",
            "%a, %d-%b-%Y %H:%M:%S %Z"
        ]
        
        for fmt in formats:
            try:
                return datetime.datetime.strptime(last_modified_str, fmt).timestamp()
            except ValueError:
                continue
        
        log(f"Could not parse last-modified header: {last_modified_str}", None, "WARNING")
        return None

    async def has_update_available(self) -> Tuple[bool, str]:
        """Improved update check with detailed feedback"""
        current_apk = self.get_current_apk_path()
        
        if not current_apk or not current_apk.exists():
            return True, "No local APK file exists"

        try:
            remote_meta = await self.get_remote_metadata()
            if not remote_meta:
                return False, "Could not retrieve remote metadata"

            # ETag-based comparison: compare stored remote ETag vs current remote ETag.
            # Main and Rescue give different ETags to the same file, so each server
            # is only compared with its own ETag.
            if remote_meta.get("etag"):
                remote_etag = remote_meta["etag"]
                state = self._load_download_state()
                stored_etag = state.get("etags", {}).get(remote_meta["server"])
                if stored_etag and stored_etag == remote_etag:
                    return False, "No updates available (ETag unchanged)"
                if stored_etag:
                    return True, f"ETag mismatch: stored={stored_etag}, remote={remote_etag}"
                if state.get("etags"):
                    return self._compare_with_other_server(state, remote_meta, current_apk)

            # Fallback to timestamp and size comparison
            remote_modified_str = remote_meta.get("last_modified")
            if remote_modified_str:
                remote_modified = self._parse_last_modified(remote_modified_str)
                if remote_modified:
                    local_modified = current_apk.stat().st_mtime
                    if remote_modified > local_modified:
                        return True, f"Remote file is newer: {datetime.datetime.fromtimestamp(remote_modified)}"

            # Size comparison
            content_length = remote_meta.get("content_length")
            if content_length and content_length.isdigit():
                remote_size = int(content_length)
                local_size = current_apk.stat().st_size
                if remote_size != local_size:
                    return True, f"Size mismatch: local={local_size}, remote={remote_size}"

            return False, "No updates available"

        except Exception as e:
            log(f"Error checking for updates: {e}", None, "ERROR")
            return False, f"Error during update check: {str(e)}"

    def _compare_with_other_server(self, state: Dict, remote_meta: Dict, current_apk: Path) -> Tuple[bool, str]:
        """
        Update check after a server change: the last download came from the other
        server, so there is no ETag to compare. Avoids downloading the same build
        again, or an older one if this server is not synchronized yet.
        """
        server = remote_meta["server"]
        remote_modified = self._parse_last_modified(remote_meta.get("last_modified"))
        stored_modified = self._parse_last_modified(state.get("last_modified"))
        same_size = bool(state.get("content_length")) and state["content_length"] == remote_meta.get("content_length")

        # Same size and copied to both servers within a day: same build
        if same_size and (not remote_modified or not stored_modified
                          or abs(remote_modified - stored_modified) < 86400):
            state["etags"][server] = remote_meta["etag"]
            self._save_download_state(state)
            return False, f"No updates available (same build on {server})"

        if remote_modified is None:
            return True, f"Different file on {server}"
        # ETag files written by older versions have no date: use the one of the local APK
        if remote_modified > (stored_modified or current_apk.stat().st_mtime):
            return True, f"Newer file on {server}: {datetime.datetime.fromtimestamp(remote_modified)}"
        return False, f"No updates available (file on {server} is not newer)"

    def _load_download_state(self) -> Dict:
        """
        Loads what is known about the last successful download:
        {"etags": {server: etag}, "last_modified": ..., "content_length": ...}
        """
        try:
            if self.config.etag_file.exists():
                content = self.config.etag_file.read_text().strip()
                if content.startswith("{"):
                    return json.loads(content)
                if content:
                    # Older versions stored only the ETag, always from the Main server
                    return {"etags": {VPS_SERVERS["main"]["host"]: content}}
        except Exception as e:
            log(f"Could not read ETag: {e}", None, "WARNING")
        return {}

    def _save_download_state(self, state: Dict):
        """Saves the state of the last successful download"""
        try:
            self.config.etag_file.parent.mkdir(parents=True, exist_ok=True)
            self.config.etag_file.write_text(json.dumps(state))
        except Exception as e:
            log(f"Could not save ETag: {e}", None, "WARNING")

    async def _download_file(self, temp_path: Path, progress_callback=None) -> Tuple[int, Dict]:
        """Downloads the MapWorld file to temp_path. Returns (bytes, metadata)"""
        async def operation(base_url: str) -> Tuple[int, Dict]:
            async with httpx.AsyncClient() as client:
                async with client.stream(
                    "GET",
                    base_url + self.config.download_path,
                    timeout=httpx.Timeout(self.config.download_timeout, connect=VPS_CONNECT_TIMEOUT)
                ) as response:
                    _ensure_vps_response(response, "file")
                    response.raise_for_status()

                    total_size = int(response.headers.get("content-length", 0))
                    downloaded = 0

                    with open(temp_path, "wb") as f:
                        async for chunk in response.aiter_bytes(chunk_size=8192):
                            f.write(chunk)
                            downloaded += len(chunk)

                            if progress_callback and total_size > 0:
                                progress = (downloaded / total_size) * 100
                                await progress_callback(progress)

                    # APK and ZIP are both ZIP files: anything else is not MapWorld
                    if not zipfile.is_zipfile(temp_path):
                        raise VPSUnavailable("downloaded file is not a valid ZIP/APK")
                    return downloaded, self._response_metadata(response)

        return await vps_call(operation)

    async def download_mapworld(self, progress_callback=None, force_version: str = None) -> Tuple[bool, Optional[Path]]:
        """Async download with improved version detection"""
        try:
            # Backup current version if exists
            backup_path = self.backup_current_version()
            
            # Ensure parent directory exists
            self.config.apk_dir.mkdir(parents=True, exist_ok=True)
            
            # Download to temporary file first
            temp_path = self.config.apk_dir / f"{self.config.apk_base_name}_temp_download.apk"
            
            # Try to extract version from URL or response headers first
            download_version = force_version
            
            # First, get headers to check for version hints
            if not download_version:
                try:
                    head_response = await vps_request(
                        "HEAD", self.config.download_path, expect="file", timeout=5
                    )
                    content_disposition = head_response.headers.get('content-disposition', '')
                    if 'filename=' in content_disposition:
                        suggested_filename = content_disposition.split('filename=')[1].strip('"\'')
                        log(f"Server suggested filename: {suggested_filename}", None, "DEBUG")
                        
                        # Try to extract version from suggested filename
                        version_match = re.search(r'(\d+\.\d+(?:\.\d+)?)', suggested_filename)
                        if version_match and self._is_valid_version(version_match.group(1)):
                            download_version = version_match.group(1)
                            log(f"Found version in server filename: {download_version}", None, "INFO")
                except Exception as e:
                    log(f"Could not get version from headers: {e}", None, "DEBUG")
            
            # Download the file
            downloaded, metadata = await self._download_file(temp_path, progress_callback)
            download_state = {
                "etags": {metadata["server"]: metadata["etag"]} if metadata["etag"] else {},
                "last_modified": metadata["last_modified"],
                "content_length": metadata["content_length"]
            }

            # Check if downloaded file is a ZIP containing an APK (e.g. MapWorld-release.zip)
            if zipfile.is_zipfile(temp_path):
                try:
                    with zipfile.ZipFile(temp_path, 'r') as zf:
                        apk_files = [f for f in zf.namelist() if f.lower().endswith('.apk')]
                        if apk_files:
                            apk_name = apk_files[0]
                            log(f"Downloaded file is a ZIP archive, extracting APK: {apk_name}", None, "INFO")
                            extracted_apk_path = self.config.apk_dir / f"{self.config.apk_base_name}_temp_extracted.apk"
                            with zf.open(apk_name) as src, open(extracted_apk_path, 'wb') as dst:
                                shutil.copyfileobj(src, dst)
                    # Only once the ZIP is closed: Windows refuses to replace an open file
                    if apk_files:
                        extracted_apk_path.replace(temp_path)
                        log(f"Successfully extracted APK from ZIP ({temp_path.stat().st_size} bytes)", None, "INFO")
                except zipfile.BadZipFile:
                    log("Downloaded file appears corrupt, continuing with raw file", None, "WARNING")

            # Extract version information from downloaded APK
            if not download_version:
                version_name, version_code = self.extract_apk_version(temp_path)
            else:
                version_name = download_version
                version_code = "0"
                log(f"Using provided version: {version_name}", None, "INFO")
            
            # If we still don't have a good version, try to get it from the APK content
            if not self._is_valid_version(version_name):
                log(f"Invalid version '{version_name}', attempting deeper analysis...", None, "WARNING")
                
                # Try to extract from APK content more aggressively
                try:
                    extracted_version = await self._deep_version_analysis(temp_path)
                    if extracted_version and self._is_valid_version(extracted_version):
                        version_name = extracted_version
                        log(f"Deep analysis found version: {version_name}", None, "INFO")
                except Exception as e:
                    log(f"Deep analysis failed: {e}", None, "DEBUG")
            
            # If we still don't have a valid version, ask user or use current date
            if not self._is_valid_version(version_name):
                # Check if there's a pattern in the download URL
                url_version = re.search(r'(\d+\.\d+(?:\.\d+)?)', self.config.download_path)
                if url_version and self._is_valid_version(url_version.group(1)):
                    version_name = url_version.group(1)
                    log(f"Found version in download URL: {version_name}", None, "INFO")
                else:
                    # Use today's date as fallback (better than timestamp)
                    today = datetime.datetime.now()
                    version_name = f"{today.year % 100}.{today.month}.{today.day}"  # 25.8.3 format
                    log(f"Using date-based version: {version_name}", None, "WARNING")
            
            log(f"Final determined version: {version_name} (code: {version_code})", None, "INFO")
            
            # Generate versioned filename
            versioned_filename = self.get_versioned_filename(version_name, version_code)
            final_path = self.config.apk_dir / versioned_filename
            
            # Check if this exact version already exists
            if final_path.exists():
                log(f"Version {version_name} already exists, checking if different...", None, "WARNING")
                
                # Compare file sizes to see if it's actually different
                existing_size = final_path.stat().st_size
                new_size = temp_path.stat().st_size
                
                if abs(existing_size - new_size) < 1024:  # Less than 1KB difference
                    log(f"Same version and size, keeping existing file", None, "INFO")
                    temp_path.unlink()
                    if backup_path and backup_path.exists():
                        backup_path.unlink()
                    if metadata["etag"]:
                        self._save_download_state(download_state)
                    return True, final_path
                else:
                    log(f"Same version but different size, updating file", None, "INFO")
                    final_path.unlink()
            
            # Move temp file to final versioned location
            temp_path.replace(final_path)
            
            log(f"Successfully downloaded MapWorld APK v{version_name} ({downloaded} bytes)", None, "INFO")
            
            # Cleanup old versions
            self.cleanup_old_versions()
            
            # Remove backup file if download was successful
            if backup_path and backup_path.exists():
                backup_path.unlink()
                log("Removed backup file after successful download", None, "DEBUG")
            
            if metadata["etag"]:
                self._save_download_state(download_state)
            await self._notify_update_downloaded("MapWorld", version_name)
            return True, final_path
            
        except Exception as e:
            log(f"Download failed: {e}", None, "ERROR")
            
            # Clean up temp file if it exists
            if temp_path and temp_path.exists():
                temp_path.unlink()
            
            # Restore backup if download failed
            if backup_path and backup_path.exists():
                try:
                    current_apk = self.get_current_apk_path()
                    if current_apk:
                        backup_path.replace(current_apk)
                        log("Restored backup after failed download", None, "INFO")
                except Exception as restore_error:
                    log(f"Error restoring backup: {restore_error}", None, "ERROR")
            
            return False, None
    
    async def _deep_version_analysis(self, apk_path: Path) -> Optional[str]:
        """Deeper analysis of APK for version information"""
        try:
            with zipfile.ZipFile(apk_path, 'r') as zip_file:
                # Search in META-INF/MANIFEST.MF
                try:
                    manifest_mf = zip_file.read('META-INF/MANIFEST.MF').decode('utf-8')
                    version_match = re.search(r'Implementation-Version:\s*([0-9]+\.[0-9]+(?:\.[0-9]+)?)', manifest_mf)
                    if version_match:
                        return version_match.group(1)
                except:
                    pass
                
                # Search in resources.arsc or other config files
                for file_name in zip_file.namelist():
                    if any(keyword in file_name.lower() for keyword in ['version', 'config', 'build']):
                        try:
                            if file_name.endswith(('.xml', '.txt', '.json', '.properties')):
                                content = zip_file.read(file_name).decode('utf-8', errors='ignore')
                                # Search for various version patterns
                                patterns = [
                                    r'"version":\s*"([0-9]+\.[0-9]+(?:\.[0-9]+)?)"',
                                    r'version=([0-9]+\.[0-9]+(?:\.[0-9]+)?)',
                                    r'app_version=([0-9]+\.[0-9]+(?:\.[0-9]+)?)',
                                    r'<version>([0-9]+\.[0-9]+(?:\.[0-9]+)?)</version>',
                                ]
                                for pattern in patterns:
                                    match = re.search(pattern, content, re.IGNORECASE)
                                    if match and self._is_valid_version(match.group(1)):
                                        return match.group(1)
                        except:
                            continue
            
            return None
        except Exception:
            return None

    async def get_installed_version(self, device_ip: str) -> Tuple[Optional[str], Optional[str]]:
        """Determines the installed MapWorld version on a device"""
        try:
            # Check ADB connection first
            connected, error = await self._check_adb_connection_async(device_ip)
            if not connected:
                log(f"Cannot check version on {device_ip}: {error}", None, "WARNING")
                return None, None
            
            # Method 1: Try to get version via dumpsys
            result = await asyncio.get_event_loop().run_in_executor(
                None,
                lambda: adb_pool.execute_command(
                    device_ip,
                    ["adb", "shell", f"dumpsys package {self.config.package_name} | grep versionName"]
                )
            )
            
            if result.returncode == 0 and result.stdout:
                # Parse version from output like "versionName=2.54"
                for line in result.stdout.split('\n'):
                    if 'versionName=' in line:
                        version_name = line.split('versionName=')[1].strip()
                        log(f"Found installed version on {device_ip}: {version_name}", device_ip, "DEBUG")
                        return version_name, None
            
            # Method 2: Try pm list with version
            result = await asyncio.get_event_loop().run_in_executor(
                None,
                lambda: adb_pool.execute_command(
                    device_ip,
                    ["adb", "shell", f"pm dump {self.config.package_name} | grep versionName"]
                )
            )
            
            if result.returncode == 0 and result.stdout:
                for line in result.stdout.split('\n'):
                    if 'versionName=' in line:
                        version_name = line.split('versionName=')[1].strip()
                        log(f"Found installed version via pm dump on {device_ip}: {version_name}", device_ip, "DEBUG")
                        return version_name, None
            
            # Method 3: Check if package exists at all
            result = await asyncio.get_event_loop().run_in_executor(
                None,
                lambda: adb_pool.execute_command(
                    device_ip,
                    ["adb", "shell", f"pm list packages | grep {self.config.package_name}"]
                )
            )
            
            if result.returncode == 0 and result.stdout and self.config.package_name in result.stdout:
                log(f"Package found on {device_ip}, but version extraction failed", device_ip, "DEBUG")
                return "unknown", None
            
            log(f"MapWorld (package: {self.config.package_name}) not installed on {device_ip}", device_ip, "INFO")
            return None, None
            
        except Exception as e:
            log(f"Error checking installed version on {device_ip}: {e}", device_ip, "ERROR")
            return None, None
    
    def compare_versions(self, version1: str, version2: str) -> int:
        """Compares two version numbers. Returns -1, 0, or 1"""
        try:
            def normalize_version(v):
                # Split version into parts and convert to integers
                parts = []
                for part in v.split('.'):
                    # Extract numeric part (ignore non-numeric suffixes)
                    numeric_part = ''.join(c for c in part if c.isdigit())
                    parts.append(int(numeric_part) if numeric_part else 0)
                return parts
            
            v1_parts = normalize_version(version1)
            v2_parts = normalize_version(version2)
            
            # Pad shorter version with zeros
            max_len = max(len(v1_parts), len(v2_parts))
            v1_parts.extend([0] * (max_len - len(v1_parts)))
            v2_parts.extend([0] * (max_len - len(v2_parts)))
            
            for i in range(max_len):
                if v1_parts[i] < v2_parts[i]:
                    return -1
                elif v1_parts[i] > v2_parts[i]:
                    return 1
            
            return 0
            
        except Exception as e:
            log(f"Error comparing versions {version1} vs {version2}: {e}", None, "ERROR")
            return 0  # Treat as equal if comparison fails

    async def should_update_device(self, device_ip: str, new_version: str) -> Tuple[bool, str]:
        """Checks if an update is needed on the device"""
        try:
            installed_version, _ = await self.get_installed_version(device_ip)
            
            if installed_version is None:
                return True, "MapWorld not installed"
            
            if installed_version == "unknown":
                return True, "Cannot determine installed version"
            
            comparison = self.compare_versions(installed_version, new_version)
            
            if comparison < 0:
                return True, f"Update available: {installed_version} ->{new_version}"
            elif comparison == 0:
                return False, f"Same version already installed: {installed_version}"
            else:
                return False, f"Newer version already installed: {installed_version} > {new_version}"
                
        except Exception as e:
            log(f"Error checking if update needed for {device_ip}: {e}", device_ip, "ERROR")
            return True, f"Error checking version, will attempt update: {str(e)}"

    async def install_mapworld(self, device_ip: str, force_install: bool = False) -> bool:
        """Optimized installation with version checking and better error handling"""
        try:
            # Get the latest APK
            current_apk = self.get_current_apk_path()
            if not current_apk or not current_apk.exists():
                log("No APK file found for installation", None, "ERROR")
                return False
            
            # Extract version info for comparison
            version_name, version_code = self.extract_apk_version(current_apk)
            
            # Check if update is needed (unless forced)
            if not force_install:
                should_update, reason = await self.should_update_device(device_ip, version_name)
                if not should_update:
                    log(f"Skipping installation on {device_ip}: {reason}", device_ip, "INFO")
                    return True  # Return True as it's not an error
                log(f"Installing on {device_ip}: {reason}", device_ip, "INFO")
            
            device_details = get_device_details(device_ip)
            device_name = device_details.get("display_name", device_ip.split(":")[0])
            
            # Check ADB connection first
            connected, error = await self._check_adb_connection_async(device_ip)
            if not connected:
                log(f"Skipping installation on {device_ip}: {error}", device_ip, "WARNING")
                return False
            
            # Execute installation command using synchronous method
            result = await asyncio.get_event_loop().run_in_executor(
                None,
                lambda: adb_pool.execute_command(
                    device_ip,
                    ["adb", "install", "-r", str(current_apk)]
                )
            )
            
            if result.returncode == 0:
                log(f"Successfully installed MapWorld v{version_name} on {device_ip}", device_ip, "INFO")
                await self._notify_update_installed(device_name, device_ip, "MapWorld", version_name)
                return True
            else:
                log(f"Installation failed on {device_ip}: {result.stderr}", device_ip, "ERROR")
                await notify_update_failed(device_name, device_ip, "MapWorld",
                                           (result.stderr or result.stdout or "adb install failed").strip()[:300])
                return False
                
        except Exception as e:
            log(f"Installation error on {device_ip}: {e}", device_ip, "ERROR")
            await notify_update_failed(_device_name(device_ip), device_ip, "MapWorld", str(e))
            return False

    def get_version_info(self) -> Dict:
        """Returns information about available versions"""
        versions = self.get_all_apk_versions()
        current_apk = self.get_current_apk_path()
        
        info = {
            "total_versions": len(versions),
            "versions": [],
            "current_version": None
        }
        
        for apk_path, version_name, version_code in versions:
            version_info = {
                "path": str(apk_path),
                "filename": apk_path.name,
                "version_name": version_name,
                "version_code": version_code,
                "size_mb": round(apk_path.stat().st_size / (1024 * 1024), 2),
                "modified": datetime.datetime.fromtimestamp(apk_path.stat().st_mtime).isoformat(),
                "is_current": apk_path == current_apk
            }
            info["versions"].append(version_info)
            
            if apk_path == current_apk:
                info["current_version"] = version_info
        
        return info

    async def _check_adb_connection_async(self, device_ip: str) -> Tuple[bool, str]:
        """Async wrapper for ADB connection check"""
        return await asyncio.get_event_loop().run_in_executor(
            None, check_adb_connection, device_ip
        )

    async def _notify_update_downloaded(self, app_name: str, version: str):
        """Async notification wrapper"""
        await notify_update_downloaded(app_name, version)

    async def _notify_update_installed(self, device_name: str, device_ip: str, app_name: str, version: str):
        """Async notification wrapper"""
        await notify_update_installed(device_name, device_ip, app_name, version)

MAPWORLD_RETRY_DELAY = 300  # seconds before trying a failed MapWorld download again

# Optimized Update Task
async def mapworld_update_task():
    """Robust Auto-Update Task with version management and better error handling"""
    updater = MapWorldUpdater()
    startup_delay = 30
    
    log(f"MapWorld update task starting in {startup_delay} seconds...", None, "INFO")
    await asyncio.sleep(startup_delay)
    
    # Log initial version info
    version_info = updater.get_version_info()
    if version_info["current_version"]:
        current = version_info["current_version"]
        log(f"Current MapWorld version: {current['version_name']} ({current['filename']})", None, "INFO")
    else:
        log("No MapWorld APK found", None, "INFO")
    
    while True:
        try:
            update_available, reason = await updater.has_update_available()
            log(f"Update check result: {reason}", None, "INFO")
            
            if update_available:
                log("New MapWorld version available, starting download...", None, "INFO")
                
                # Download with progress logging
                async def log_progress(progress):
                    if progress % 10 == 0:  # Log every 10%
                        log(f"Download progress: {progress:.1f}%", None, "INFO")
                
                download_success, apk_path = await updater.download_mapworld(log_progress)
                if not download_success:
                    log("Download failed, skipping installation", None, "ERROR")
                    await asyncio.sleep(MAPWORLD_RETRY_DELAY)  # never retry in a tight loop
                    continue
                
                # Log new version info
                if apk_path:
                    version_name, version_code = updater.extract_apk_version(apk_path)
                    log(f"Successfully downloaded MapWorld v{version_name} (code: {version_code})", None, "INFO")
                
                # Install on all connected devices
                config = load_config()
                devices = config.get("devices", [])
                
                if not devices:
                    log("No devices configured for installation", None, "WARNING")
                    continue
                
                # Parallel installation with limited concurrency and better reporting
                semaphore = asyncio.Semaphore(3)  # Max 3 concurrent installations
                
                async def install_on_device_with_info(device):
                    async with semaphore:
                        device_ip = device["ip"]
                        device_name = device.get("name", device_ip.split(":")[0])
                        
                        try:
                            # Check current installed version first
                            installed_version, _ = await updater.get_installed_version(device_ip)
                            log(f"Device {device_name} ({device_ip}): "
                                      f"installed={installed_version or 'Not installed'}", device_ip, "INFO")
                            
                            result = await updater.install_mapworld(device_ip)
                            
                            if result:
                                final_version, _ = await updater.get_installed_version(device_ip)
                                log(f"Device {device_name}: Installation successful, "
                                          f"now running v{final_version or 'unknown'}", device_ip, "INFO")
                            else:
                                log(f"Device {device_name}: Installation failed", device_ip, "WARNING")
                            
                            return result
                            
                        except Exception as e:
                            log(f"Device {device_name}: Installation error: {e}", device_ip, "ERROR")
                            return False
                
                # Execute installations
                tasks = [install_on_device_with_info(device) for device in devices]
                results = await asyncio.gather(*tasks, return_exceptions=True)
                
                # Count results
                successful_installs = 0
                skipped_installs = 0
                failed_installs = 0
                
                for i, result in enumerate(results):
                    if isinstance(result, Exception):
                        failed_installs += 1
                        log(f"Device {devices[i]['ip']}: Exception during installation: {result}", devices[i]['ip'], "ERROR")
                    elif result is True:
                        successful_installs += 1
                    elif result is False:
                        failed_installs += 1
                    else:
                        skipped_installs += 1
                
                total_devices = len(devices)
                log(f"Installation summary: {successful_installs} successful, "
                          f"{skipped_installs} skipped, {failed_installs} failed "
                          f"out of {total_devices} devices", None, "INFO")
                
                # Log final version status
                final_version_info = updater.get_version_info()
                log(f"Available versions: {final_version_info['total_versions']}", None, "INFO")
        
        except Exception as e:
            log(f"Auto-update error: {e}", None, "ERROR")
            import traceback
            traceback.print_exc()
        
        # Wait for next check
        check_interval = updater.config.check_interval_hours * 3600
        log(f"Next update check in {updater.config.check_interval_hours} hours", None, "DEBUG")
        await asyncio.sleep(check_interval)

# Optimized Scheduled Task
async def scheduled_update_task():
    """
    Improved scheduled update checks with flexible configuration
    """
    # Configurable update times
    update_hours = [3, 15]  # 3:00 AM and 3:00 PM
    last_run_dates = set()
    
    while True:
        try:
            now = datetime.datetime.now()
            today = now.date()
            current_hour = now.hour
            
            # Check if it's time for an update check
            should_run = (
                current_hour in update_hours and 
                now.minute < 5 and  # Within first 5 minutes of the hour
                (today, current_hour) not in last_run_dates
            )
            
            if should_run:
                log(f"Running scheduled update check at {now}", None, "INFO")
                
                # MapWorld Updates
                updater = MapWorldUpdater()
                update_available, reason = await updater.has_update_available()
                
                if update_available:
                    log(f"Scheduled update triggered: {reason}", None, "INFO")
                    download_success, apk_path = await updater.download_mapworld()
                    
                    if download_success and apk_path:
                        version_name, version_code = updater.extract_apk_version(apk_path)
                        log(f"Scheduled download completed: MapWorld v{version_name}", None, "INFO")
                    else:
                        log("Scheduled download failed", None, "ERROR")
                
                # PoGO Updates (offloaded, see run_apk_check_and_notify)
                await run_apk_check_and_notify()
                
                # Mark this hour as completed for today
                last_run_dates.add((today, current_hour))
                
                # Clean up old entries (keep only last 7 days)
                cutoff_date = today - datetime.timedelta(days=7)
                last_run_dates = {
                    (date, hour) for date, hour in last_run_dates 
                    if date >= cutoff_date
                }
                
                log("Scheduled update check completed", None, "INFO")
            
            # Check every minute
            await asyncio.sleep(60)
            
        except Exception as e:
            log(f"Error in scheduled update task: {e}", None, "ERROR")
            import traceback
            traceback.print_exc()
            await asyncio.sleep(300)  # Wait 5 minutes on error

async def check_all_device_versions() -> Dict:
    """Checks MapWorld versions on all configured devices"""
    updater = MapWorldUpdater()
    config = load_config()
    devices = config.get("devices", [])
    
    if not devices:
        return {"error": "No devices configured"}
    
    results = {}
    
    async def check_device_version(device):
        device_ip = device["ip"]
        device_name = device.get("name", device_ip.split(":")[0])
        
        try:
            installed_version, _ = await updater.get_installed_version(device_ip)
            connected, connection_error = await updater._check_adb_connection_async(device_ip)
            
            return {
                "device_name": device_name,
                "device_ip": device_ip,
                "installed_version": installed_version,
                "connected": connected,
                "connection_error": connection_error if not connected else None,
                "status": "installed" if installed_version else "not_installed"
            }
        except Exception as e:
            return {
                "device_name": device_name,
                "device_ip": device_ip,
                "installed_version": None,
                "connected": False,
                "connection_error": str(e),
                "status": "error"
            }
    
    # Check all devices in parallel
    tasks = [check_device_version(device) for device in devices]
    device_results = await asyncio.gather(*tasks)
    
    # Get current downloadable version
    current_apk = updater.get_current_apk_path()
    available_version = None
    if current_apk and current_apk.exists():
        available_version, _ = updater.extract_apk_version(current_apk)
    
    # Organize results
    for device_result in device_results:
        device_ip = device_result["device_ip"]
        results[device_ip] = device_result
        
        # Add update status
        if available_version and device_result["installed_version"]:
            if device_result["installed_version"] != "unknown":
                comparison = updater.compare_versions(
                    device_result["installed_version"], 
                    available_version
                )
                if comparison < 0:
                    device_result["update_available"] = True
                    device_result["update_info"] = f"{device_result['installed_version']} ->{available_version}"
                elif comparison == 0:
                    device_result["update_available"] = False
                    device_result["update_info"] = "Up to date"
                else:
                    device_result["update_available"] = False
                    device_result["update_info"] = f"Newer version installed: {device_result['installed_version']}"
            else:
                device_result["update_available"] = True
                device_result["update_info"] = "Version unknown, update recommended"
        elif available_version:
            device_result["update_available"] = True
            device_result["update_info"] = f"Not installed, can install v{available_version}"
        else:
            device_result["update_available"] = False
            device_result["update_info"] = "No APK available for installation"
    
    # Add summary
    total_devices = len(device_results)
    connected_devices = sum(1 for r in device_results if r["connected"])
    installed_devices = sum(1 for r in device_results if r["status"] == "installed")
    update_needed = sum(1 for r in device_results if r.get("update_available", False))
    
    summary = {
        "total_devices": total_devices,
        "connected_devices": connected_devices,
        "installed_devices": installed_devices,
        "updates_needed": update_needed,
        "available_version": available_version,
        "devices": results
    }
    
    return summary

# Helper functions for version management
def get_mapworld_version_info() -> Dict:
    """Public function to retrieve version information"""
    updater = MapWorldUpdater()
    return updater.get_version_info()

async def install_specific_version(device_ip: str, version_name: str = None) -> bool:
    """Installs a specific version on a device"""
    updater = MapWorldUpdater()
    
    if version_name:
        # Search for specific version
        versions = updater.get_all_apk_versions()
        target_apk = None
        
        for apk_path, v_name, v_code in versions:
            if v_name == version_name:
                target_apk = apk_path
                break
        
        if not target_apk:
            log(f"Version {version_name} not found", None, "ERROR")
            return False
        
        # Temporarily set APK as "current" for installation
        current_apk = updater.get_current_apk_path()
        if current_apk != target_apk:
            # Backup current
            backup_name = f"{current_apk.stem}_temp_backup{current_apk.suffix}"
            backup_path = current_apk.parent / backup_name
            if current_apk and current_apk.exists():
                shutil.copy2(current_apk, backup_path)
            
            # Copy target to current position
            temp_current = current_apk.parent / f"temp_current_{target_apk.name}"
            shutil.copy2(target_apk, temp_current)
            
            try:
                result = await updater.install_mapworld(device_ip)
                
                # Restore original current
                if backup_path.exists():
                    backup_path.replace(current_apk)
                    backup_path.unlink(missing_ok=True)
                
                temp_current.unlink(missing_ok=True)
                return result
                
            except Exception as e:
                # Cleanup on error
                temp_current.unlink(missing_ok=True)
                if backup_path.exists():
                    backup_path.replace(current_apk)
                raise e
    
    # Install current version
    return await updater.install_mapworld(device_ip)

def cleanup_mapworld_versions(keep_versions: int = None) -> int:
    """Manual cleanup of old versions"""
    updater = MapWorldUpdater()
    
    if keep_versions is not None:
        original_keep = updater.config.keep_previous_versions
        updater.config.keep_previous_versions = keep_versions
        
    try:
        versions_before = len(updater.get_all_apk_versions())
        updater.cleanup_old_versions()
        versions_after = len(updater.get_all_apk_versions())
        
        removed_count = versions_before - versions_after
        log(f"Cleanup completed: removed {removed_count} old versions", None, "INFO")
        return removed_count
        
    finally:
        if keep_versions is not None:
            updater.config.keep_previous_versions = original_keep

def fix_apk_version(current_filename: str, correct_version: str) -> bool:
    """Renames an APK file with the correct version"""
    try:
        updater = MapWorldUpdater()
        current_path = updater.config.apk_dir / current_filename
        
        if not current_path.exists():
            log(f"File {current_filename} not found", None, "ERROR")
            return False
        
        # Validate new version
        if not updater._is_valid_version(correct_version):
            log(f"Invalid version format: {correct_version}", None, "ERROR")
            return False
        
        # Create new filename
        new_filename = updater.get_versioned_filename(correct_version, "0")
        new_path = updater.config.apk_dir / new_filename
        
        if new_path.exists():
            log(f"Target filename {new_filename} already exists", None, "WARNING")
            return False
        
        # Rename
        current_path.rename(new_path)
        log(f"Renamed {current_filename} ->{new_filename}", None, "INFO")
        
        return True
        
    except Exception as e:
        log(f"Error renaming APK: {e}", None, "ERROR")
        return False

async def force_download_with_version(version: str) -> bool:
    """Downloads MapWorld and forces a specific version"""
    try:
        updater = MapWorldUpdater()
        
        log(f"Force downloading MapWorld with version {version}", None, "INFO")
        success, apk_path = await updater.download_mapworld(force_version=version)
        
        if success and apk_path:
            log(f"Successfully downloaded and set version to {version}", None, "INFO")
            return True
        else:
            log("Force download failed", None, "ERROR")
            return False
            
    except Exception as e:
        log(f"Error during force download: {e}", None, "ERROR")
        return False

def debug_apk_version(filename: str = None) -> None:
    """Debug function to find all versions in an APK"""
    try:
        updater = MapWorldUpdater()
        
        if filename:
            apk_path = updater.config.apk_dir / filename
        else:
            apk_path = updater.get_current_apk_path()
        
        if not apk_path or not apk_path.exists():
            print(f"APK file not found: {apk_path}")
            return
        
        print(f"\n=== DEBUG: Analyzing {apk_path.name} ===")
        
        # Enable debug mode
        version, code = updater.extract_apk_version(apk_path, debug=True)
        
        print(f"\nFinal result: {version} (code: {code})")
        
    except Exception as e:
        print(f"Error during debug analysis: {e}")

def quick_fix_version() -> bool:
    """Quick repair of current version to 2.55"""
    try:
        updater = MapWorldUpdater()
        current_apk = updater.get_current_apk_path()
        
        if not current_apk:
            log("No current APK found", None, "ERROR")
            return False
        
        # Correct to probably right version
        correct_version = "2.55"  # Adjustable based on current MapWorld version
        
        new_filename = updater.get_versioned_filename(correct_version, "0")
        new_path = current_apk.parent / new_filename
        
        if new_path.exists():
            log(f"Target file {new_filename} already exists, removing old file", None, "WARNING")
            current_apk.unlink()
        else:
            current_apk.rename(new_path)
        
        log(f"Fixed version: {current_apk.name} ->{new_filename}", None, "INFO")
        return True
        
    except Exception as e:
        log(f"Error fixing version: {e}", None, "ERROR")
        return False

async def redownload_with_correct_version(correct_version: str = "2.55") -> bool:
    """Downloads MapWorld again and forces correct version"""
    try:
        updater = MapWorldUpdater()
        backup_path = None
        
        # Backup current if exists
        current_apk = updater.get_current_apk_path()
        if current_apk:
            backup_path = current_apk.with_suffix('.backup')
            current_apk.rename(backup_path)
            log(f"Backed up current APK to {backup_path.name}", None, "INFO")
        
        # Download with correct version
        log(f"Re-downloading MapWorld with correct version {correct_version}", None, "INFO")
        success, new_path = await updater.download_mapworld(force_version=correct_version)
        
        if success:
            log(f"Successfully re-downloaded with version {correct_version}", None, "INFO")
            
            # Remove backup if successful
            if backup_path and backup_path.exists():
                backup_path.unlink()
                log("Removed backup file", None, "INFO")
            
            return True
        else:
            log("Re-download failed", None, "ERROR")
            
            # Restore backup
            if backup_path and backup_path.exists():
                backup_path.rename(current_apk)
                log("Restored backup file", None, "INFO")
            
            return False
            
    except Exception as e:
        log(f"Error during re-download: {e}", None, "ERROR")
        return False

def list_mapworld_versions() -> None:
    """Shows all available MapWorld versions"""
    try:
        updater = MapWorldUpdater()
        info = updater.get_version_info()
        
        print(f"\n=== MapWorld Versions ({info['total_versions']} total) ===")
        
        for i, version in enumerate(info['versions']):
            status = " [CURRENT]" if version['is_current'] else ""
            print(f"{i+1:2d}. {version['filename']}{status}")
            print(f"    Version: {version['version_name']} (code: {version['version_code']})")
            print(f"    Size: {version['size_mb']} MB")
            print(f"    Modified: {version['modified']}")
            print()
        
        if info['current_version']:
            print(f"Current version: {info['current_version']['version_name']}")
        else:
            print("No current version found")
            
    except Exception as e:
        print(f"Error listing versions: {e}")
            
# PIF Version Management Functions
PIF_MODULE_DIR = BASE_DIR / "data" / "modules" / "playintegrityfork"
PIF_GITHUB_API = "https://api.github.com/repos/osm0sis/PlayIntegrityFork/releases?per_page=10"

# Magisk ids used by the PlayIntegrity modules. Fix and Fork both install as
# "playintegrityfix", so the folder does not tell which one is installed: the
# name in module.prop does.
PIF_MODULE_IDS = ("playintegrityfix", "playintegrityfork")

def parse_module_prop(text: str) -> Dict[str, str]:
    """Parses a Magisk module.prop (key=value lines)."""
    prop = {}
    for line in (text or "").splitlines():
        key, separator, value = line.strip().partition("=")
        if separator and key and not key.startswith("#"):
            prop[key.strip()] = value.strip()
    return prop

def read_module_zip_prop(module_path) -> Dict[str, str]:
    """Reads module.prop from a module ZIP, empty dict if it is not a usable Magisk module."""
    try:
        with zipfile.ZipFile(module_path, 'r') as zf:
            prop = parse_module_prop(zf.read("module.prop").decode("utf-8", errors="ignore"))
    except (OSError, KeyError, zipfile.BadZipFile) as e:
        log(f"Cannot read module.prop from {module_path}: {e}", None, "ERROR")
        return {}
    # The id ends up in shell commands: only accept what Magisk itself allows
    if not prop.get("version") or not re.fullmatch(r'[a-zA-Z][a-zA-Z0-9._-]+', prop.get("id", "")):
        log(f"Invalid module.prop in {module_path}", None, "ERROR")
        return {}
    return prop

def module_kind(prop: Dict[str, str]) -> str:
    """"Fork" (osm0sis) or "Fix" (chiteroman, KOWX712...), from the module name."""
    return "Fork" if "fork" in prop.get("name", "").lower() else "Fix"

def module_version_text(prop: Dict[str, str]) -> str:
    """Module version without the leading "v"."""
    return re.sub(r'^v(?=\d)', '', prop.get("version", ""))

def is_same_module(prop_a: Dict[str, str], prop_b: Dict[str, str]) -> bool:
    """
    True when both module.prop belong to the same project: same kind and, when
    both have an update URL, same GitHub owner.
    """
    if module_kind(prop_a) != module_kind(prop_b):
        return False
    owners = []
    for prop in (prop_a, prop_b):
        match = re.search(r'(?:/gh|githubusercontent\.com|github\.com)/([^/]+)/', prop.get("updateJson", ""))
        owners.append(match.group(1).lower() if match else None)
    return None in owners or owners[0] == owners[1]

def module_needs_update(installed: str, latest: str, releases: list) -> bool:
    """
    Compares the installed version with the latest one of the same project.
    releases is sorted by date: version numbers alone are not reliable, e.g.
    KOWX712 went from v19.2 back to v4.3.
    """
    if installed in (latest, releases[0]["version"]):
        return False
    if any(release["version"] == installed for release in releases):
        return True
    return parse_version(installed) < parse_version(latest)

def group_module_releases(versions: list) -> Dict[str, list]:
    """Releases of each source repository, newest first."""
    groups = {}
    for version in versions:
        groups.setdefault(version["source_repo"], []).append(version)
    return groups

# GitHub API cache for module versions
github_api_cache = {}
GITHUB_CACHE_TTL = 3600  # 1 hour cache

def clear_github_api_cache():
    """Clears the GitHub API cache to force fresh data on next request"""
    global github_api_cache
    github_api_cache.clear()
    log("GitHub API cache cleared", None, "CONFIG")

async def fetch_repo_versions(repo: str, source_name: str, max_retries: int = 3, errors: list = None):
    """
    Fetches available versions from a specific GitHub repo.
    Use max_retries=1 when a user is waiting for the answer. The reason of a
    failed request is added to errors, to tell it from a repo without releases.
    """
    errors = errors if errors is not None else []
    api_url = f"https://api.github.com/repos/{repo}/releases?per_page=10"
    timeout_values = [10, 15, 20]
    
    for attempt in range(max_retries):
        try:
            timeout = timeout_values[attempt]
            log(f"Fetching releases from {source_name} ({repo}) - attempt {attempt + 1}/{max_retries}", None, "API")
            
            async with httpx.AsyncClient(
                follow_redirects=True,
                timeout=httpx.Timeout(timeout),
                limits=httpx.Limits(max_connections=5)
            ) as client:
                
                headers = {
                    "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
                    "Accept": "application/vnd.github.v3+json",
                    "X-GitHub-Api-Version": "2022-11-28"
                }
                
                response = await client.get(api_url, headers=headers)
                
                if response.status_code == 200:
                    try:
                        releases = response.json()
                        if not releases or not isinstance(releases, list):
                            log(f"Empty or invalid releases data from {source_name}", None, "API")
                            return []
                        
                        versions = []
                        for release in releases:
                            if not isinstance(release, dict):
                                continue
                                
                            tag_name = release.get("tag_name", "").strip()
                            if not tag_name:
                                continue
                                
                            version = tag_name.lstrip("v")
                            published_at = release.get("published_at", "")
                            
                            assets = release.get("assets", [])
                            if not isinstance(assets, list):
                                continue
                                
                            # Newest ZIP: a release can get a fixed build later (e.g. v4.7 and v4.7-1)
                            zip_asset = max(
                                (asset for asset in assets
                                 if isinstance(asset, dict) and
                                 asset.get("name", "").endswith(".zip") and
                                 asset.get("browser_download_url")),
                                key=lambda asset: asset.get("created_at") or "",
                                default=None
                            )
                            
                            if zip_asset:
                                versions.append({
                                    "version": version,
                                    "tag_name": tag_name,
                                    "published_at": published_at,
                                    "release_url": f"https://github.com/{repo}/releases/tag/{quote(tag_name)}",
                                    "download_url": zip_asset.get("browser_download_url"),
                                    "filename": zip_asset.get("name"),
                                    "module_type": "fork" if "fork" in zip_asset["name"].lower() else "fix",
                                    "source_name": source_name,
                                    "source_repo": repo
                                })
                        
                        log(f"Fetched {len(versions)} versions from {source_name}", None, "VERSION")
                        return versions
                        
                    except (json.JSONDecodeError, KeyError, TypeError) as e:
                        log(f"Invalid API response from {source_name}: {str(e)}", None, "ERROR")
                        return []
                        
                elif response.status_code == 403:
                    log(f"GitHub API rate limit exceeded for {source_name}", None, "API")
                    errors.append("GitHub API rate limit exceeded, try again later")
                    if attempt < max_retries - 1:
                        await asyncio.sleep(300)
                        continue
                        
                elif response.status_code == 404:
                    log(f"GitHub repository not found: {repo}", None, "ERROR")
                    errors.append("Repository not found")
                    return []
                    
                else:
                    log(f"GitHub API HTTP {response.status_code} for {source_name}", None, "API")
                
        except (httpx.TimeoutException, httpx.ConnectTimeout, httpx.ReadTimeout) as e:
            log(f"Network timeout for {source_name}: {str(e)}", None, "ERROR")
        except (httpx.HTTPError, httpx.RequestError) as e:
            log(f"Network error for {source_name}: {str(e)}", None, "ERROR")
        except Exception as e:
            log(f"Unexpected error for {source_name}: {str(e)}", None, "ERROR")
        
        if attempt < max_retries - 1:
            wait_time = 2 ** attempt
            await asyncio.sleep(wait_time)
    
    log(f"Failed to fetch versions from {source_name} after {max_retries} attempts", None, "ERROR")
    if not errors:
        errors.append("GitHub could not be reached")
    return []

async def get_source_releases(repo: str, source_name: str) -> tuple:
    """Returns (releases, error) of one source for the Settings page, using the cache when possible"""
    now = time.time()
    for key in ("module_versions", f"releases:{repo}"):
        cached, timestamp = github_api_cache.get(key, ([], 0))
        releases = [v for v in cached if v["source_repo"] == repo]
        if releases and now - timestamp < GITHUB_CACHE_TTL:
            return releases, None
    
    errors = []
    releases = await fetch_repo_versions(repo, source_name, max_retries=1, errors=errors)
    if errors:
        return [], errors[0]
    releases.sort(key=lambda x: x["published_at"] or "", reverse=True)
    github_api_cache[f"releases:{repo}"] = (releases, now)
    return releases, None

async def fetch_available_module_versions():
    """Fetches available PlayIntegrity modules from all enabled GitHub sources with caching, newest first"""
    cache_key = "module_versions"
    current_time = time.time()
    
    # Check cache first
    if cache_key in github_api_cache:
        cached_data, timestamp = github_api_cache[cache_key]
        if current_time - timestamp < GITHUB_CACHE_TTL:
            log(f"Using cached module versions ({int((current_time - timestamp)/60)}min old)", None, "VERSION")
            return cached_data
    
    # Get enabled sources from config
    config = load_config()
    sources = config.get("pif_module_sources", [])
    enabled_sources = [s for s in sources if s.get("enabled", True)]
    
    if not enabled_sources:
        log("No enabled module sources found, using default", None, "CONFIG")
        enabled_sources = [{"name": "PlayIntegrityFork (Official)", "repo": "osm0sis/PlayIntegrityFork", "enabled": True}]
    
    PIF_MODULE_DIR.mkdir(parents=True, exist_ok=True)
    
    # Fetch from all enabled sources concurrently
    all_versions = []
    tasks = []
    
    for source in enabled_sources:
        repo = source.get("repo", "")
        name = source.get("name", repo)
        if repo:
            tasks.append(fetch_repo_versions(repo, name))
    
    if tasks:
        results = await asyncio.gather(*tasks, return_exceptions=True)
        for result in results:
            if isinstance(result, list):
                all_versions.extend(result)
            elif isinstance(result, Exception):
                log(f"Error fetching from source: {result}", None, "ERROR")
    
    # Sort all versions by release date (newest first): version numbers of
    # different projects cannot be compared
    if all_versions:
        all_versions.sort(key=lambda x: x["published_at"] or "", reverse=True)
        log(f"Total versions from all sources: {len(all_versions)}", None, "VERSION")
        # Cache the successful result
        github_api_cache[cache_key] = (all_versions, current_time)
        return all_versions
    
    log("No versions found from any source", None, "ERROR")
    return []

async def fetch_available_pif_versions():
    """
    Compatibility function to maintain backward compatibility with existing code.
    Simply calls fetch_available_module_versions.
    """
    return await fetch_available_module_versions()

async def download_module_version(version_info):
    """Downloads a PlayIntegrity module and saves it with the original filename, in a folder per source"""
    try:
        version = version_info["version"]
        download_url = version_info["download_url"]
        filename = version_info["filename"]
        
        module_dir = PIF_MODULE_DIR / version_info["source_repo"].replace("/", "_")
        module_dir.mkdir(parents=True, exist_ok=True)
        module_path = module_dir / filename
        
        if module_path.exists():
            log(f"Module version {version} already downloaded", None, "UPDATE")
            return module_path
        
        log(f"Downloading module version {version}", None, "UPDATE")
        async with httpx.AsyncClient(follow_redirects=True) as client:
            headers = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36",
                "Accept": "application/octet-stream",
                "Accept-Encoding": "gzip, deflate, br"
            }
            
            download_response = await client.get(download_url, headers=headers, timeout=30)
            
            if download_response.status_code != 200:
                log(f"Download failed with status code: {download_response.status_code}", None, "ERROR")
                return None
                
            content_type = download_response.headers.get("content-type", "").lower()
            if "html" in content_type:
                log("GitHub returned HTML instead of ZIP, using alternative method", None, "API")
                
                direct_url = download_url.replace("/api.github.com/repos/", "/github.com/")
                direct_url = direct_url.replace("/releases/assets/", "/releases/download/v")
                direct_url = direct_url.replace("/download/v", "/download/v" + version + "/")
                
                log(f"Trying alternative URL: {direct_url}", None, "API")
                alt_response = await client.get(direct_url, headers=headers, timeout=30)
                
                if alt_response.status_code != 200:
                    log(f"Alternative download failed: {alt_response.status_code}", None, "ERROR")
                    return None
                    
                content_type = alt_response.headers.get("content-type", "").lower()
                if "html" in content_type:
                    log("Alternative method also returned HTML, unable to download ZIP", None, "ERROR")
                    return None
                    
                download_response = alt_response
            
            with open(module_path, "wb") as f:
                f.write(download_response.content)
            
            if not zipfile.is_zipfile(module_path):
                log("Downloaded file is not a valid ZIP", None, "ERROR")
                module_path.unlink()
                return None

            if not read_module_zip_prop(module_path):
                log("Downloaded file is not a Magisk module", None, "ERROR")
                module_path.unlink()
                return None
        
        log(f"Downloaded module version {version}", None, "UPDATE")
        return module_path
        
    except Exception as e:
        log(f"Error downloading module version {version}: {str(e)}", None, "ERROR")
        traceback.print_exc()
        return None

async def get_all_module_versions_for_ui():
    """Returns the releases of all enabled sources for UI display, newest first"""
    versions = await fetch_available_module_versions()

    for version in versions:
        version["name"] = f"PlayIntegrity{version['module_type'].capitalize()} {version['version']}"

    return {
        "all": versions,
        "fork": [v for v in versions if v["module_type"] == "fork"],
        "fix": [v for v in versions if v["module_type"] == "fix"],
        "preferred": "all"
    }

async def get_pif_versions_for_ui():
    """
    Returns the available PlayIntegrity modules for UI, newest first.
    """
    return await fetch_available_module_versions()

async def fetch_pif_version(version_info):
    """Compatibility wrapper for download_module_version"""
    return await download_module_version(version_info)

async def install_pif_module(device_ip: str, pif_module_path=None):
    """Compatibility wrapper for install_module_with_progress"""
    return await install_module_with_progress(device_ip, pif_module_path)

# Optimized Module Update Task
def _scan_devices_for_module_update(config: dict, targets: list) -> list:
    """
    Blocking, serial scan of all configured devices to find which ones need
    a PlayIntegrity module update. Involves multiple ADB/subprocess calls
    per device (connection check + up to 4 version lookups), so this must
    always be called via run_in_executor from async code - never inline on
    the event loop, or it will stall the entire server (including startup)
    for the duration of the whole scan.

    targets: latest module of each enabled source, {"path", "prop", "releases"}.
    A device is only updated with the module it already has (Fix or Fork):
    replacing one with the other is left to the user, from the Status page.

    Returns: list of (device_id, target)
    """
    devices_to_update = []

    for device in config.get("devices", []):
        device_id = device["ip"]

        connected, error = check_adb_connection(device_id)
        if not connected:
            log(f"ADB not reachable, skipping update check: {error}", device_id, "UPDATE")
            continue

        version_info = version_manager.get_version_info(device_id, force_refresh=False)
        installed_prop = (version_info or {}).get("module_prop")

        # Skip devices without any module installed
        if not installed_prop:
            log("No PlayIntegrity module found, skipping", device_id, "UPDATE")
            continue

        target = next((t for t in targets if is_same_module(installed_prop, t["prop"])), None)
        if not target:
            log(f"Installed module ({version_info['module_version']}) does not come from an enabled source, "
                f"skipping - install it once from the Status page to switch", device_id, "UPDATE")
            continue

        installed = module_version_text(installed_prop)
        latest = module_version_text(target["prop"])
        if module_needs_update(installed, latest, target["releases"]):
            log(f"Update needed: {installed} -> {latest}", device_id, "UPDATE")
            devices_to_update.append((device_id, target))

    return devices_to_update


async def optimized_module_update_task():
    """Checks and installs PlayIntegrity module updates from the enabled sources"""
    while True:
        try:
            config = load_config()

            log("Checking for PlayIntegrity module updates...", None, "UPDATE")

            versions = await fetch_available_module_versions()

            # Latest module of each enabled source
            targets = []
            for repo, releases in group_module_releases(versions).items():
                log(f"Latest module version from {repo}: {releases[0]['version']}", None, "VERSION")
                module_path = await download_module_version(releases[0])
                if module_path:
                    targets.append({
                        "path": module_path,
                        "prop": read_module_zip_prop(module_path),
                        "releases": releases
                    })

            if not targets:
                log("No module available from the enabled sources, skipping check", None, "UPDATE")
                await asyncio.sleep(3 * 3600)
                continue

            if not config.get("pif_auto_update_enabled", True):
                log("Module auto-update disabled, module downloaded but not installed", None, "UPDATE")
                await asyncio.sleep(3 * 3600)
                continue

            # Find devices needing update
            # Runs in a worker thread - see _scan_devices_for_module_update()
            # docstring for why this must never run directly on the event loop.
            loop = asyncio.get_event_loop()
            devices_to_update = await loop.run_in_executor(
                None, _scan_devices_for_module_update, config, targets
            )

            update_count = len(devices_to_update)
            if update_count > 0:
                log(f"Installing module update on {update_count} devices", None, "UPDATE")

                for device_id, target in devices_to_update:
                    try:
                        await install_module_with_progress(device_id, target["path"])

                        # Mark device for version refresh
                        version_manager.mark_for_refresh(device_id)

                    except Exception as e:
                        log(f"Error installing module: {str(e)}", device_id, "ERROR")

                log("Module update complete", None, "UPDATE")

                status_data = await get_status_data()
                await ws_manager.broadcast(status_data)
            else:
                log("No module updates needed", None, "UPDATE")

        except Exception as e:
            log(f"Module Auto-Update Error: {str(e)}", None, "ERROR")
            import traceback
            traceback.print_exc()

        await asyncio.sleep(3 * 3600)

async def install_module_with_progress(device_ip: str, module_path=None):
    """Installs a PIF module and sends a Discord notification if it fails."""
    module_prop = read_module_zip_prop(module_path) if module_path else {}
    success = await _install_module_with_progress_impl(device_ip, module_path, module_prop)
    if not success:
        await notify_update_failed(_device_name(device_ip), format_device_id(device_ip),
                                   f"PlayIntegrity{module_kind(module_prop)}",
                                   "module installation failed, see logs")
    return success

async def _install_module_with_progress_impl(device_ip: str, module_path, module_prop: Dict[str, str]):
    """Installs a PlayIntegrity module (Fix or Fork) with progress updates for the UI"""
    global update_in_progress, current_progress

    kind = module_kind(module_prop)
    label = f"PlayIntegrity{kind}"
    device_id = format_device_id(device_ip)
    backup_dir = "/data/adb/rotomina_pif_backup"
    backup_source = None  # module folder moved to backup_dir, to restore on failure

    async def adb(*args):
        """Runs an ADB command in a worker thread"""
        return await asyncio.get_event_loop().run_in_executor(
            None, adb_pool.execute_command, device_id, ["adb", *args]
        )

    async def su(command: str):
        """Runs a root shell command on the device"""
        return await adb("shell", f"su -c '{command}'")

    def output_of(result) -> str:
        return f"{result.stderr or ''}\n{result.stdout or ''}".strip()[-500:]

    def is_expected(result) -> bool:
        """True when the output is the module.prop of the module being installed"""
        found = parse_module_prop(result.stdout)
        return result.returncode == 0 and all(
            found.get(key) == module_prop.get(key) for key in ("id", "version", "versionCode")
        )

    try:
        # Mark device as in update
        mark_device_in_update(device_ip, f"pif-{kind.lower()}")

        # Broadcast immediately so UI shows spinner
        status_data = await get_status_data()
        await ws_manager.broadcast(status_data)

        update_progress(5)

        # Verify this device is in the config
        config = load_config()
        device_in_config = any(dev["ip"] == device_id for dev in config.get("devices", []))
        if not device_in_config:
            log("Not found in config, aborting module installation", device_id, "ERROR")
            return False

        if not module_prop:
            log(f"Not a valid module file: {module_path}", device_id, "ERROR")
            return False

        version = module_version_text(module_prop)
        module_id = module_prop["id"]
        module_dir = f"/data/adb/modules/{module_id}"
        log(f"Starting {label} {version} installation", device_id, "UPDATE")
        update_progress(10)

        loop = asyncio.get_event_loop()
        if not await loop.run_in_executor(None, adb_pool.ensure_connected, device_id):
            log("Cannot connect for module installation", device_id, "ERROR")
            return False

        device_details = await loop.run_in_executor(None, get_device_details, device_id)
        device_name = device_details.get("display_name", device_ip.split(":")[0])

        update_progress(15)

        # First check if Magisk is installed and available
        magisk_check = await su("magisk -v")
        if magisk_check.returncode != 0 or "not found" in output_of(magisk_check):
            log(f"Magisk not available: {output_of(magisk_check)}", device_id, "ERROR")
            return False

        update_progress(25)
        log(f"Pushing {label} module", device_id, "UPDATE")

        push_result = await adb("push", str(module_path), "/data/local/tmp/pif.zip")
        if push_result.returncode != 0:
            log(f"Failed to push module: {output_of(push_result)}", device_id, "ERROR")
            return False

        update_progress(40)

        # An update keeps the old folder, because the module installers copy the
        # user's settings from it (e.g. custom.pif.prop). When Fix replaces Fork or
        # vice versa those files do not fit, so the folder is moved away first.
        installed = await su(f"cat {module_dir}/module.prop")
        installed_prop = parse_module_prop(installed.stdout) if installed.returncode == 0 else {}
        if installed_prop and not is_same_module(installed_prop, module_prop):
            log(f"Replacing PlayIntegrity{module_kind(installed_prop)} with {label}", device_id, "UPDATE")
            moved = await su(f"rm -rf {backup_dir} && mv {module_dir} {backup_dir}")
            if moved.returncode != 0:
                log(f"Could not move the old module away: {output_of(moved)}", device_id, "ERROR")
                return False
            backup_source = module_dir

        log(f"Installing {label} module", device_id, "UPDATE")
        install_result = await su("magisk --install-module /data/local/tmp/pif.zip")
        if install_result.returncode != 0:
            log(f"Module installation failed: {output_of(install_result)}", device_id, "ERROR")
            return False

        update_progress(60)

        # Verify module was installed: until the reboot Magisk keeps it in modules_update
        verify_result = await su(
            f"cat /data/adb/modules_update/{module_id}/module.prop 2>/dev/null || cat {module_dir}/module.prop"
        )
        if not is_expected(verify_result):
            log(f"Module not found after installation: {output_of(verify_result)}", device_id, "ERROR")
            return False

        # The new module is in place: remove what it replaces
        backup_source = None
        leftovers = [backup_dir] + [f"/data/adb/modules/{other}" for other in PIF_MODULE_IDS if other != module_id]
        await su(f"rm -rf {' '.join(leftovers)}")
        await adb("shell", "rm -f /data/local/tmp/pif.zip")

        update_progress(70)
        log(f"Rebooting to apply {label} module", device_id, "UPDATE")
        await notify_device_reboot(device_name, device_id, f"applying {label} module {version}")

        if not await reboot_and_wait(device_id):
            log("Did not come back online after reboot, installation status uncertain", device_id, "ERROR")
            return False

        update_progress(95)

        # Final verification, root access can take a moment after the boot
        for attempt in range(6):
            final_verify = await su(f"cat {module_dir}/module.prop")
            if is_expected(final_verify):
                break
            await asyncio.sleep(5)
        else:
            log(f"Module not properly installed after reboot: {output_of(final_verify)}", device_id, "ERROR")
            return False

        module_enabled = await su(f"[ -f {module_dir}/disable ] && echo disabled || echo enabled")
        if "disabled" in module_enabled.stdout:
            log("Warning: Module is installed but appears to be disabled", device_id, "UPDATE")

        # Clear update status BEFORE refreshing version info,
        # otherwise get_version_info() skips refresh for devices marked as in_update
        clear_device_update_status(device_ip)

        device_status_cache.clear()
        version_manager.mark_for_refresh(device_id)
        log(f"{label} {version} successfully installed", device_id, "UPDATE")

        # Clear GitHub API cache to ensure fresh version info on next check
        clear_github_api_cache()

        # Now that we've verified installation, send notification
        await notify_update_installed(device_name, device_id, label, version)

        status_data = await get_status_data()
        await ws_manager.broadcast(status_data)

        update_progress(100)
        await asyncio.sleep(2)

        return True

    except Exception as e:
        log(f"Module installation error: {str(e)}", device_ip, "ERROR")
        traceback.print_exc()
        return False

    finally:
        if backup_source:
            try:
                restored = await su(f"rm -rf {backup_source} && mv {backup_dir} {backup_source}")
                log("Previous module restored" if restored.returncode == 0
                    else f"Could not restore the previous module: {output_of(restored)}", device_id, "UPDATE")
            except Exception as e:
                log(f"Could not restore the previous module: {e}", device_id, "ERROR")
        # Clear update status
        update_in_progress = False
        current_progress = 0
        clear_device_update_status(device_ip)

def parse_version(v: str):
    """
    Parses a version string (e.g. "1.2.3" or "v1.2.3") into a tuple of integers.
    Suffixes are ignored: "4.9-inject-s" is (4, 9, 0), "4.7-1-inject-s" is (4, 7, 1).
    If the string is not correctly formatted, an empty tuple is returned.
    """
    try:
        match = re.match(r'v?(\d+(?:[.-]\d+)*)', v.strip())
        if not match:
            return ()
        parts = [int(part) for part in re.split(r'[.-]', match.group(1))]
            
        while len(parts) < 3:
            parts.append(0)
        return tuple(parts)
    except Exception as e:
        log(f"Error parsing version '{v}': {e}", None, "ERROR")
        return ()

# Optimized Device Monitoring
async def optimized_device_monitoring():
    """
    Optimized device monitoring with fixed notification logic to ensure
    both offline and online notifications are properly sent.
    """
    device_last_status = {}  # Track previous status for change detection
    monitoring_interval = 60  # seconds
    notification_cooldown = 300  # seconds (5 minutes) between repeated notifications
    
    while True:
        try:
            config = load_config()
            current_time = time.time()
            
            # Find all devices that should be monitored
            monitored_devices = [
                dev for dev in config.get("devices", [])
                if dev.get("control_enabled", False)
            ]
            
            for device in monitored_devices:
                device_id = device["ip"]
                display_name = device.get("display_name", device_id.split(":")[0])
                
                # Skip devices currently being updated
                if device_id in devices_in_update and devices_in_update[device_id]["in_update"]:
                    update_type = devices_in_update[device_id]["update_type"]
                    update_duration = int(current_time - devices_in_update[device_id]["started_at"])
                    log(f"Update in progress ({update_type}, {update_duration}s) - skipping monitoring", device_id, "MONITOR")
                    continue
                
                # Get current status from the status cache (populated by API updates)
                status = device_status_cache.get(device_id, {})
                if not status:
                    log("No status data available, skipping monitoring", device_id, "MONITOR")
                    continue
                
                # Extract data from the status cache
                is_alive = status.get("is_alive", False)
                mem_free = status.get("mem_free", 0)
                adb_status = status.get("adb_status", False)
                runtime = status.get("runtime", None)
                last_runtime = status.get("last_runtime", None)
                
                # Get notification timestamps to prevent spam
                last_offline_notification = status.get("last_offline_notification", 0)
                last_online_notification = status.get("last_online_notification", 0)
                
                # Get last known status of the device 
                was_alive = device_last_status.get(device_id, {}).get("is_alive")
                
                # If we don't have previous status (first run), assume null state
                if was_alive is None:
                    # Initialize status without sending notifications
                    device_last_status[device_id] = {"is_alive": is_alive}
                    log(f"Status tracking initialized: is_alive={is_alive}", device_id, "MONITOR")
                    # Announce the state found at startup, so Discord does not keep
                    # showing the state from before Rotomina was restarted
                    if is_alive:
                        # Skip if "online" was just announced (e.g. by watch_back_online after an update)
                        if current_time - last_online_notification > notification_cooldown:
                            await notify_device_online(display_name, device_id)
                            status["last_online_notification"] = current_time
                        else:
                            log("Online already announced recently - skipping startup notification", device_id, "MONITOR")
                    else:
                        await notify_device_offline(display_name, device_id)
                        status["last_offline_notification"] = current_time
                        status["offline_announced"] = True
                    status["last_status_change"] = current_time
                    device_status_cache[device_id] = status
                    continue
                
                # Check for status change to send notifications
                # Device just went offline
                if was_alive and not is_alive:
                    # Check if we need to send notification (respect cooldown)
                    if current_time - last_offline_notification > notification_cooldown:
                        log("Offline - notification sent", device_id, "MONITOR")
                        await notify_device_offline(display_name, device_id)
                        
                        # Update notification timestamp
                        status["last_offline_notification"] = current_time
                        status["offline_announced"] = True
                        device_status_cache[device_id] = status
                    else:
                        log("Offline notification in cooldown", device_id, "MONITOR")
                
                # Device just came back online
                elif not was_alive and is_alive:
                    # Always answer an announced "offline" with an "online", otherwise
                    # Discord keeps showing the device as offline; the cooldown only
                    # applies when no offline was announced (e.g. it was in cooldown)
                    if status.get("offline_announced") or current_time - last_online_notification > notification_cooldown:
                        log("Online - notification sent", device_id, "MONITOR")
                        await notify_device_online(display_name, device_id)
                        
                        # Update notification timestamp
                        status["last_online_notification"] = current_time
                        status["offline_announced"] = False
                        device_status_cache[device_id] = status
                    else:
                        log("Online notification in cooldown", device_id, "MONITOR")
                
                # Format runtime for display
                runtime_formatted = format_runtime(runtime) if runtime is not None else "N/A"
                last_runtime_formatted = format_runtime(last_runtime) if last_runtime is not None else "N/A"
                
                # Format memory value
                mem_mb = mem_free / 1024 if mem_free > 0 else 0
                
                # Format status for log output
                status_text = "OK" if is_alive else "OFFLINE"
                memory_status = f"{mem_mb:.2f}/{device.get('memory_threshold', 200)}MB"

                log(f"Status: {status_text} | Mem: {memory_status} | Runtime: {runtime_formatted}" + (f" | Last: {last_runtime_formatted}" if last_runtime is not None else ""), device_id, "MONITOR")
                
                if not adb_status:
                    log("ADB not reachable, skipping monitoring", device_id, "MONITOR")
                    continue
                
                # Check if restart is needed
                threshold = device.get("memory_threshold", 200)
                restart_needed = False
                restart_reason = ""
                
                if not is_alive:
                    restart_needed = True
                    restart_reason = "API reports device as offline"
                
                elif mem_free > 0 and mem_free < threshold * 1024:
                    # Restart if memory is below the configured threshold
                    restart_needed = True
                    restart_reason = f"Low memory: {mem_mb:.2f} MB (Threshold: {threshold} MB)"
    
                    # Check notification cooldown for memory restart
                    last_memory_notification = status.get("last_memory_notification", 0)
                    if current_time - last_memory_notification > notification_cooldown:
                        await notify_memory_restart(display_name, device_id, mem_free, threshold)
                        status["last_memory_notification"] = current_time
                        device_status_cache[device_id] = status
                    else:
                        # Memory is below threshold but not critically low
                        log("Memory below threshold but not critical", device_id, "MONITOR")
                
                # Always check if the device was restarted recently to avoid restart loops
                last_restart_time = status.get("last_restart_time", 0)
                time_since_last_restart = current_time - last_restart_time
                min_restart_interval = 900  # 15 minutes minimum between restarts
                
                if restart_needed and time_since_last_restart < min_restart_interval:
                    minutes_to_wait = (min_restart_interval - time_since_last_restart) / 60
                    log(f"Restart needed but restarted {time_since_last_restart:.0f}s ago - waiting {minutes_to_wait:.1f} min", device_id, "MONITOR")
                    restart_needed = False
                
                # Handle restart if needed
                if restart_needed:
                    log(f"Restart: {restart_reason}", device_id, "MONITOR")
                    success = await optimized_app_start(device_id, True)
                    
                    # Record restart time
                    device_status_cache[device_id]["last_restart_time"] = current_time
                    
                    if success:
                        log("Apps restarted successfully", device_id, "MONITOR")
                        # Low memory restarts are already announced by notify_memory_restart
                        if not is_alive:
                            await notify_apps_restarted(display_name, device_id, restart_reason)
                        # Do not mark the device alive here: the apps were only just
                        # started. If it was offline, last status stays offline, so the
                        # next API poll reporting it alive is seen as an offline->online
                        # change and sends "Device Online" (the offline announced in this
                        # same check would otherwise never be answered)
                    else:
                        log("App restart failed", device_id, "ERROR")
                        await notify_apps_restart_failed(display_name, device_id, restart_reason)

                # Always update last status to track changes
                device_last_status[device_id] = {
                    "is_alive": is_alive
                }
                
            # Update UI with current status
            status_data = await get_status_data()
            await ws_manager.broadcast(status_data)
                
        except Exception as e:
            log(f"Monitoring error: {str(e)}", None, "ERROR")
            traceback.print_exc()
        
        # Wait until next check
        await asyncio.sleep(monitoring_interval)

# Installation Functions
async def perform_installations(device_ips: List[str], apk_path: Path, apk_type: str = "google"):
    """
    Performs installations on multiple devices with progress tracking.
    Uses the optimized installation process.
    
    Args:
        device_ips: List of device IPs to install on
        apk_path: Path to APK file (Samsung) or extract directory (Google)
        apk_type: "google" for .apkm (extracted folder), "samsung" for .apk (single file)
    """
    global update_in_progress, current_progress
    
    try:
        update_in_progress = True
        total_devices = len(device_ips)
        
        device_increment = 100 / total_devices if total_devices > 0 else 100
        
        for index, ip in enumerate(device_ips, 1):
            try:
                start_progress = int((index - 1) * device_increment)
                end_progress = int(index * device_increment)
                
                update_progress(start_progress)
                log(f"Update {index}/{total_devices} started ({apk_type})", ip, "UPDATE")
                
                # Run installation with progress tracking
                success = await optimized_perform_installation(ip, apk_path, apk_type)
                
                if success:
                    log("Update successful", ip, "UPDATE")
                else:
                    log("Update failed", ip, "ERROR")
                
                update_progress(end_progress)
                
            except Exception as e:
                log(f"Update error: {str(e)}", ip, "ERROR")
                update_progress(int(index * device_increment))
                clear_device_update_status(ip)
        
        update_progress(100)
        
        # Update UI with new status
        status_data = await get_status_data()
        await ws_manager.broadcast(status_data)
        
        await asyncio.sleep(2)
        
    finally:
        update_in_progress = False
        current_progress = 0

_workers_format_logged = set()
_workers_field_used = {}  # device-level API field the worker count was read from (for logs)

# Key names (lowercase, without "_") meaning "workers connected/online" and
# "workers in use", for the device-level worker fields of RotomNG
_WORKERS_ONLINE_KEYS = ("workersconnected", "connectedworkers", "workersonline", "onlineworkers",
                        "workersactive", "activeworkers", "workercount", "workerscount", "workers")
_WORKERS_IN_USE_KEYS = ("workersinuse", "inuseworkers", "workersallocated", "allocatedworkers",
                        "workersbusy", "busyworkers")

def _as_count(value):
    """Number of workers from an int, a numeric string or a list of workers."""
    if isinstance(value, bool):
        return None
    if isinstance(value, int):
        return value
    if isinstance(value, str) and value.strip().isdigit():
        return int(value.strip())
    if isinstance(value, list):
        return len(value)
    return None

def _device_level_workers(device_data: dict):
    """
    Reads the worker counts stored on the device entry itself:
    (in_use, online), or None when the device has no such field.
    Handles a plain count, a list of workers, or a dict such as
    {"connected": 250, "in_use": 7}.
    """
    fields = {k.lower().replace("_", ""): v for k, v in device_data.items()}
    online = in_use = None

    for key in _WORKERS_ONLINE_KEYS:
        if key in fields:
            _workers_field_used["online"] = key
            value = fields[key]
            if isinstance(value, dict):
                sub = {k.lower().replace("_", ""): v for k, v in value.items()}
                for sub_key in ("connected", "online", "active", "count", "total"):
                    if sub_key in sub and _as_count(sub[sub_key]) is not None:
                        online = _as_count(sub[sub_key])
                        break
                for sub_key in ("inuse", "allocated", "busy"):
                    if sub_key in sub and _as_count(sub[sub_key]) is not None:
                        in_use = _as_count(sub[sub_key])
                        break
            else:
                online = _as_count(value)
            if online is not None:
                break

    for key in _WORKERS_IN_USE_KEYS:
        if key in fields and _as_count(fields[key]) is not None:
            in_use = _as_count(fields[key])
            break

    if online is None:
        return None
    return (in_use if in_use is not None else online), online

def _count_device_workers(api_data: dict, device_data: dict):
    """
    Counts the Rotom workers of a device: (allocated, connected), or (None, None)
    when the API gives no worker list or the device was not found.
    Works with both Rotom (camelCase) and RotomNG (snake_case) payloads.
    """
    if not device_data:
        return None, None
    # RotomNG: the worker count is a field of the device itself
    device_level = _device_level_workers(device_data)
    if device_level is not None:
        return device_level
    workers = api_data.get("workers")
    if not isinstance(workers, list):
        if device_data and not _workers_format_logged:
            # Logged once, to find where this Rotom version puts its workers
            _workers_format_logged.add(True)
            log(f"No worker data found in Rotom API - top-level keys: {list(api_data.keys())}, "
                f"device fields: { {k: v for k, v in device_data.items() if not isinstance(v, (dict, list))} }", None, "API")
        return None, None
    device_key = device_data.get("deviceId") or device_data.get("device_id")
    device_origin = (device_data.get("origin") or "").strip().lower()
    connected = allocated = 0
    for worker in workers:
        worker_device = worker.get("deviceId") or worker.get("device_id")
        if device_key:
            if worker_device != device_key:
                continue
        elif not device_origin or not (worker.get("origin") or "").strip().lower().startswith(device_origin):
            continue
        connected += 1
        if worker.get("isAllocated", worker.get("is_allocated", False)):
            allocated += 1
    return allocated, connected

def get_pogo_started_at(device_id: str, package: str = "com.nianticlabs.pokemongo"):
    """
    Returns when the PoGo process was started on the device (unix timestamp),
    or None if it is not running or cannot be read. Computed from the process
    start time in /proc/<pid>/stat (clock ticks since boot, 100/s on Android)
    and /proc/uptime, so it survives Rotomina restarts.
    """
    try:
        script = (
            f"pid=$(pidof {package} | cut -d' ' -f1); "
            "[ -n \"$pid\" ] && echo $(cut -d' ' -f22 /proc/$pid/stat) $(cut -d' ' -f1 /proc/uptime)"
        )
        result = adb_pool.execute_command(device_id, ["adb", "shell", script], timeout=5)
        parts = result.stdout.split()
        if result.returncode != 0 or len(parts) != 2:
            return None
        start_ticks, uptime = int(parts[0]), float(parts[1])
        elapsed = uptime - start_ticks / 100.0
        if elapsed < 0:
            return None
        return time.time() - elapsed
    except Exception:
        return None

def _find_api_device(api_data: dict, device_id: str, display_name: str):
    """
    Finds the entry of a device in the Rotom API response, by the device name
    (second part of the origin, like the Magisk module checker) or by its IP.
    Returns None when not found.
    """
    display_name = (display_name or "").lower()
    # Network device (IP:port) or USB device (serial number)
    is_network_device = ":" in device_id and all(c.isdigit() or c == '.' or c == ':' for c in device_id)
    device_ip_for_matching = device_id.split(":")[0] if is_network_device else None

    for api_device in api_data.get("devices", []):
        origin = (api_device.get("origin") or "").lower()
        # Split origin by ' • ' to isolate named parts (e.g. "prefix • devicename").
        # Use exact equality on parts to avoid substring false positives.
        # E.g. display_name "x96-1" must not match origin part "x96-10" / "x96-11".
        origin_parts = [part.strip() for part in origin.split(" • ")]
        # Match device name against the second part (index 1), like Magisk:
        # (.origin | split(" • ")[1]) == $name
        # This avoids false positives when the prefix equals the device name.
        if display_name and len(origin_parts) > 1 and display_name == origin_parts[1]:
            return api_device
        # IP can appear in any part of origin
        if device_ip_for_matching and device_ip_for_matching in origin_parts:
            return api_device
    return None

WORKERS_LIVE_INTERVAL = 2  # seconds between two worker counts for the Workers column

async def workers_live_task():
    """
    Keeps the Workers column in real time: polls the Rotom API every
    WORKERS_LIVE_INTERVAL seconds, only reads the worker counts (no ADB) and
    pushes a small "workers" message to the pages when a count changed.
    The full status loop is slower because it also checks ADB for every device.
    """
    async with httpx.AsyncClient() as client:
        while True:
            try:
                config = load_config()
                if all(key in config for key in ["rotomApiUrl", "rotomApiUser", "rotomApiPass"]) \
                        and ws_manager.active_connections:
                    response = await client.get(
                        config["rotomApiUrl"],
                        auth=(config["rotomApiUser"], config["rotomApiPass"]),
                        timeout=5
                    )
                    if response.status_code == 200:
                        api_data = response.json()
                        changes = {}
                        for dev in config.get("devices", []):
                            device_id = dev["ip"]
                            device_data = _find_api_device(api_data, device_id, dev.get("display_name", ""))
                            _, online = _count_device_workers(api_data, device_data or {})
                            cache = device_status_cache.get(device_id)
                            if cache is None:
                                continue
                            cache["workers_live_at"] = time.time()
                            if cache.get("workers_connected") == online:
                                continue
                            log(f"Workers online: {cache.get('workers_connected')} -> {online} "
                                f"(API field: {_workers_field_used.get('online', 'workers list')})", device_id, "MONITOR")
                            cache["workers_connected"] = online
                            changes[device_id] = {
                                "workers_online": online,
                                "workers_max": (dev.get("furtif_config") or {}).get("RotomMaxWorkers"),
                            }
                        if changes:
                            await ws_manager.broadcast({"type": "workers", "devices": changes})
            except Exception as e:
                log(f"Workers live update error: {e}", None, "API")
            await asyncio.sleep(WORKERS_LIVE_INTERVAL)

# API Status Update - Optimized to reduce ADB calls
async def update_api_status():
    """Periodically updates device status information from API with reduced ADB calls"""
    device_last_status = {}  # Track previous status for change detection
    
    while True:
        try:
            config = load_config()
            current_time = time.time()
            
            # Check if the required API configuration exists
            if not all(key in config for key in ["rotomApiUrl", "rotomApiUser", "rotomApiPass"]):
                log("API configuration incomplete, skipping check", None, "API")
                await asyncio.sleep(60)
                continue
                
            async with httpx.AsyncClient() as client:
                auth = (config["rotomApiUser"], config["rotomApiPass"])
                response = await client.get(
                    config["rotomApiUrl"], 
                    auth=auth, 
                    timeout=10
                )
                
                # Check for successful response
                if response.status_code != 200:
                    log(f"API returned status code {response.status_code}", None, "API")
                    await asyncio.sleep(60)
                    continue
                    
                try:
                    api_data = response.json()
                except json.JSONDecodeError:
                    log("Failed to parse API response as JSON", None, "ERROR")
                    await asyncio.sleep(60)
                    continue

            # Process each device
            for dev in config.get("devices", []):
                device_id = dev["ip"]  # This can be either IP:port or serial number
                
                # Find matching device data in the API response
                details = get_device_details(device_id)
                device_data = _find_api_device(api_data, device_id, details.get("display_name", ""))
                
                if not device_data:
                    device_data = {}
                    log(f"No matching device data found for {device_id} in API response", device_id, "MONITOR")
                else:
                    # Try RotomNG format first, then fallback to RotomNG legacy format
                    mem_free_kb = device_data.get('last_memory', {}).get('free', 'N/A')
                    if mem_free_kb == 'N/A':
                        mem_free_kb = device_data.get('lastMemory', {}).get('memFree', 'N/A')
                    log(f"Found device data for {device_id}: memFree={mem_free_kb}", device_id, "MONITOR")
                
                # Get current status values from cache
                current_cache = device_status_cache.get(device_id, {})
                
                # Improved initialization of runtime tracking
                if device_id not in device_runtimes:
                    device_runtimes[device_id] = {
                        "start_time": current_time if current_cache.get("is_alive", False) else None,
                        "last_runtime": None
                    }
                    log("Runtime tracking initialized", device_id, "MONITOR")
                
                # Add a variable to track when a device was first detected as offline
                first_detected_offline = current_cache.get("first_detected_offline", 0)
                
                # Handle memory values - if API returns 0, device is likely rebooting
                # Keep 0 so memory threshold checks are skipped (condition: mem_free > 0)
                # Try RotomNG format first, then fallback to RotomNG legacy format
                new_mem_free = device_data.get("last_memory", {}).get("free", 0)
                if new_mem_free == 0:
                    new_mem_free = device_data.get("lastMemory", {}).get("memFree", 0)
                mem_free = new_mem_free
                
                if new_mem_free == 0:
                    log("Memory=0 - device likely rebooting, skipping memory checks", device_id, "MONITOR")
                
                workers_allocated, workers_connected = _count_device_workers(api_data, device_data)

                # Handle isAlive status with improved grace period logic
                current_is_alive = current_cache.get("is_alive", False)
                # Try RotomNG format first, then fallback to RotomNG legacy format
                new_is_alive = device_data.get("is_connected", False)
                if not new_is_alive:
                    new_is_alive = device_data.get("isAlive", False)
                
                # If device is newly detected as offline
                if current_is_alive and not new_is_alive:
                    # Store the timestamp of first offline detection
                    if first_detected_offline == 0:
                        first_detected_offline = current_time
                        log(f"First detected offline at {datetime.datetime.fromtimestamp(current_time).strftime('%H:%M:%S')}", device_id, "MONITOR")
                # If device is online again, reset the offline detection timestamp
                elif new_is_alive:
                    first_detected_offline = 0
                
                # Check if the grace period is still active (60 seconds)
                grace_period = 60
                if (not new_is_alive and current_is_alive and first_detected_offline > 0 and 
                    (current_time - first_detected_offline < grace_period)):
                    log(f"Reported not alive but in grace period ({int(current_time - first_detected_offline)}s)", device_id, "MONITOR")
                    is_alive = True
                else:
                    # Outside grace period or never detected as offline
                    is_alive = new_is_alive
                    
                    # If a device is now officially marked as offline (after grace period)
                    if not is_alive and current_is_alive and first_detected_offline > 0:
                        log(f"Now officially offline after grace period ({int(current_time - first_detected_offline)}s)", device_id, "MONITOR")
                
                # ADB connection is checked only when needed
                adb_status = True  # Assume connected unless proven otherwise
                adb_error = ""
                
                # Only check ADB connection if device is alive or for devices needing status check
                if is_alive or not current_cache.get("adb_status", False):
                    loop = asyncio.get_event_loop()
                    adb_status, adb_error = await loop.run_in_executor(
                        None, check_adb_connection, device_id
                    )
                else:
                    # Reuse last status if device is offline
                    adb_status = current_cache.get("adb_status", False)
                    adb_error = current_cache.get("adb_error", "")
                
                # Check if device was offline and is now online (rebooted/restarted)
                prev_status = device_last_status.get(device_id, {})
                prev_is_alive = prev_status.get("is_alive", False)
                
                # Calculate current runtime
                current_runtime = None
                
                if is_alive and device_runtimes[device_id]["start_time"]:
                    current_runtime = current_time - device_runtimes[device_id]["start_time"]
                
                # Improved offline/online transition handling
                # If device just came back online - reset runtime counter
                if is_alive and not prev_is_alive:
                    log("Changed from offline to online, resetting runtime counter", device_id, "MONITOR")
                    
                    # Don't overwrite existing last_runtime when coming back online
                    # Preserve the existing last_runtime value from the cache
                    existing_last_runtime = current_cache.get("last_runtime")
                    
                    # Only set a new runtime if there isn't already a valid one
                    if existing_last_runtime is None and current_cache.get("runtime") is not None and current_cache.get("runtime") > 60:
                        log(f"Storing previous runtime: {format_runtime(current_cache.get('runtime'))}", device_id, "MONITOR")
                        device_runtimes[device_id]["last_runtime"] = current_cache.get("runtime")
                    elif existing_last_runtime is not None:
                        log(f"Preserving existing last_runtime: {format_runtime(existing_last_runtime)}", device_id, "MONITOR")
                        device_runtimes[device_id]["last_runtime"] = existing_last_runtime
                    
                    # Set new start time
                    device_runtimes[device_id]["start_time"] = current_time
                    current_runtime = 0  # Just started
                    
                    # Force version refresh
                    version_manager.mark_for_refresh(device_id)
                
                # Handle online to offline transition as well
                elif not is_alive and prev_is_alive:
                    log("Changed from online to offline, preserving runtime", device_id, "MONITOR")
                    # If we have a current runtime when going offline, store it
                    previous_runtime = current_cache.get("runtime", None)
                    if previous_runtime is not None and previous_runtime > 60:
                        log(f"Storing previous runtime: {format_runtime(previous_runtime)}", device_id, "MONITOR")
                        device_runtimes[device_id]["last_runtime"] = previous_runtime
                        device_runtimes[device_id]["start_time"] = None
                
                # Runtime = how long PoGo has been running on the device, read via ADB
                # (the counter above only knows since when Rotomina sees it alive and
                # restarts at 0 whenever Rotomina restarts). Re-read every minute to
                # also catch PoGo restarts that the API never reported as offline.
                runtime_info = device_runtimes[device_id]
                if is_alive and adb_status and (
                        current_time - runtime_info.get("measured_at", 0) > 60 or not prev_is_alive):
                    pogo_package = (dev.get("furtif_config") or {}).get("PackageName") or "com.nianticlabs.pokemongo"
                    started_at = await asyncio.get_event_loop().run_in_executor(
                        None, get_pogo_started_at, device_id, pogo_package
                    )
                    runtime_info["measured_at"] = current_time
                    if started_at:
                        previous_start = runtime_info.get("start_time")
                        # PoGo restarted since the last measure: keep how long the previous run lasted
                        if (runtime_info.get("measured") and previous_start
                                and started_at - previous_start > 60):
                            runtime_info["last_runtime"] = started_at - previous_start
                            log(f"PoGo restarted, previous runtime: {format_runtime(runtime_info['last_runtime'])}", device_id, "MONITOR")
                        runtime_info["start_time"] = started_at
                        runtime_info["measured"] = True
                        current_runtime = current_time - started_at
                elif is_alive and runtime_info.get("measured") and runtime_info.get("start_time"):
                    current_runtime = current_time - runtime_info["start_time"]

                # Update device status cache with all values
                device_status_cache[device_id] = {
                    "is_alive": is_alive,
                    "mem_free": mem_free,
                    "workers_allocated": workers_allocated,
                    # The live task keeps a fresher count: keep it while it is running, so
                    # this slower loop does not send an older value back to the page
                    "workers_connected": current_cache.get("workers_connected") if current_time - current_cache.get("workers_live_at", 0) < 10 else workers_connected,
                    "workers_live_at": current_cache.get("workers_live_at", 0),
                    "last_update": current_time,
                    "adb_status": adb_status,
                    "adb_error": adb_error,
                    "first_detected_offline": first_detected_offline,
                    "last_notification_time": current_cache.get("last_notification_time", 0),
                    # Keep the monitor's cooldown/restart timestamps, otherwise they are
                    # lost on every poll and the same notification is sent again
                    "last_online_notification": current_cache.get("last_online_notification", 0),
                    "last_offline_notification": current_cache.get("last_offline_notification", 0),
                    "last_memory_notification": current_cache.get("last_memory_notification", 0),
                    "last_restart_time": current_cache.get("last_restart_time", 0),
                    "last_status_change": current_cache.get("last_status_change", 0),
                    "offline_announced": current_cache.get("offline_announced", False),
                    # Raw API state, without the grace period: used to see the short drop
                    # of a manual restart, which the grace period hides
                    "api_alive": new_is_alive,
                    "api_alive_changed": current_time if new_is_alive != current_cache.get("api_alive", new_is_alive) else current_cache.get("api_alive_changed", 0),
                    "last_details_check": current_cache.get("last_details_check", 0),
                    "runtime": current_runtime if current_runtime and current_runtime > 0 else None,
                    "last_runtime": device_runtimes[device_id]["last_runtime"] if device_runtimes[device_id]["last_runtime"] and device_runtimes[device_id]["last_runtime"] > 60 else current_cache.get("last_runtime")
                }
                
                # Store current status for next comparison
                device_last_status[device_id] = {
                    "is_alive": is_alive
                }
                
                # Format runtime for display
                runtime_str = ""
                if current_runtime is not None and current_runtime > 0:
                    runtime_str = f" - Runtime: {format_runtime(current_runtime)}"
                    if device_runtimes[device_id]["last_runtime"] is not None and device_runtimes[device_id]["last_runtime"] > 60:
                        runtime_str += f" (last runtime: {format_runtime(device_runtimes[device_id]['last_runtime'])})"
                
                # Version info is only refreshed once every 5 minutes to reduce ADB calls
                if is_alive and adb_status and current_time - current_cache.get("last_details_check", 0) > 300:
                    # Only fetch on demand (triggered by state changes)
                    device_status_cache[device_id]["last_details_check"] = current_time

                    # The Workers column needs RotomMaxWorkers, stored only once the Rotom
                    # config has been opened in Settings: read it from the device once
                    if "RotomMaxWorkers" not in (dev.get("furtif_config") or {}):
                        live_cfg = await asyncio.get_event_loop().run_in_executor(
                            None, read_device_furtif_config, device_id
                        )
                        if live_cfg and "RotomMaxWorkers" in live_cfg:
                            cfg = load_config()
                            for cfg_dev in cfg.get("devices", []):
                                if cfg_dev["ip"] == device_id:
                                    cfg_dev.setdefault("furtif_config", {}).update(live_cfg)
                                    save_config(cfg)
                                    log(f"Max workers read from device: {live_cfg['RotomMaxWorkers']}", device_id, "CONFIG")
                                    break

            # Send device status update to all WebSocket clients
            status_data = await get_status_data()
            await ws_manager.broadcast(status_data)

        except Exception as e:
            log(f"API update error: {str(e)}", None, "ERROR")
            import traceback
            traceback.print_exc()
        
        # Use the configured check interval or default to 5 seconds
        check_interval = config.get("api_check_interval", 5)
        await asyncio.sleep(check_interval)

def format_memory(mem_kb: int) -> str:
    """
    Converts memory values to readable formats
    Input value is in KB (not Bytes)!
    """
    try:
        if not mem_kb:
            return "N/A"
            
        size = float(mem_kb)
        
        if size < 1024:
            return f"{size:.1f} kB".replace(".", ",")
            
        size = size / 1024
        
        if size < 1024:
            return f"{size:.1f} MB".replace(".", ",")
            
        size = size / 1024
        return f"{size:.2f} GB".replace(".", ",")
    except:
        return "N/A"

def format_runtime(seconds):
    """Formats seconds to a readable format: Xh Ymin"""
    if seconds is None:
        return "unknown"
    
    hours = int(seconds // 3600)
    minutes = int((seconds % 3600) // 60)
    return f"{hours}h {minutes}m"

# WebSocket Status Data Function
async def get_status_data(apk_type: str = "google"):
    """Collects status data for WebSocket updates, similar to /api/status endpoint"""
    config = load_config()
    devices = []
    
    # Always get local versions only for dropdown display
    versions = get_available_local_versions("all")
    pogo_latest = versions.get("latest", {}).get("version", "N/A")
    pogo_previous = versions.get("previous", {}).get("version", "N/A")

    current_time = time.time()
    last_version_debug = getattr(get_status_data, 'last_version_debug', 0)
    if not hasattr(get_status_data, 'last_versions') or get_status_data.last_versions != (pogo_latest, pogo_previous) or current_time - last_version_debug > 300:
        log(f"Status data - Latest: {pogo_latest}, Previous: {pogo_previous} (local only)", None, "INFO")
        get_status_data.last_versions = (pogo_latest, pogo_previous)
        get_status_data.last_version_debug = current_time
    
    for dev in config["devices"]:
        ip = dev["ip"]
        status = device_status_cache.get(ip, {})
        details = get_device_details(ip)
        current_runtime = status.get("runtime")
        last_runtime = status.get("last_runtime")
        runtime_formatted = format_runtime(current_runtime) if current_runtime is not None else "N/A"
        last_runtime_formatted = format_runtime(last_runtime) if last_runtime is not None else "N/A"

        default_status = {
            "is_alive": False,
            "mem_free": 0,
            "last_update": 0,
            "adb_status": False,
            "adb_error": "No connection",
            "last_runtime": None
        }
        status = {**default_status, **status}
        
        # Check if device is in update process
        in_update = False
        update_info = ""
        formatted_ip = format_device_id(ip)
        if formatted_ip in devices_in_update and devices_in_update[formatted_ip]["in_update"]:
            in_update = True
            update_type = devices_in_update[formatted_ip]["update_type"]
            update_duration = int(time.time() - devices_in_update[formatted_ip]["started_at"])
            update_info = f"{update_type} ({update_duration}s)"
        
        devices.append({
            "display_name": details.get("display_name", ip.split(":")[0]),
            "ip": ip,
            "status": status.get("adb_status", False),
            "adb_error": status.get("adb_error", ""),
            "is_alive": status["is_alive"],
            "pogo": details.get("pogo_version", "N/A"),
            "pogo_type": pogo_type_of_device(dev),
            "mitm": details.get("mitm_version", "N/A"),
            "module": details.get("module_version", "N/A"),
            "mem_free": status.get("mem_free", 0),
            # x/y in the UI: workers online in Rotom / RotomMaxWorkers of the device config
            "workers_online": status.get("workers_connected"),
            "workers_max": (dev.get("furtif_config") or {}).get("RotomMaxWorkers"),
            "last_update": status["last_update"],
            "control_enabled": dev.get("control_enabled", False),
            "in_update": in_update,
            "update_info": update_info,
            "runtime": current_runtime,
            "last_runtime": last_runtime
        })
    
    return {
        "devices": devices,
        "now": time.time(),
        "pogo_latest": pogo_latest,
        "pogo_previous": pogo_previous,
        "pif_auto_update_enabled": config.get("pif_auto_update_enabled", True),
        "pogo_auto_update_enabled": config.get("pogo_auto_update_enabled", True),
        "update_in_progress": update_in_progress,
        "update_progress": current_progress,
        "apk_type": apk_type
    }

def is_logged_in(request: Request) -> bool:
    return request.session.get("logged_in", False)

def update_progress(progress: int):
    """
    Updates the global progress indicator for UI updates
    
    Args:
        progress: Integer value between 0-100 representing progress percentage
    """
    global current_progress
    current_progress = progress

def require_login(request: Request):
    if not is_logged_in(request):
        return RedirectResponse(url="/login", status_code=302)
    return None

def is_htmx_request(request: Request) -> bool:
    """Check if the request is coming from HTMX"""
    return request.headers.get("HX-Request") == "true"

def get_template_context(request: Request, **kwargs):
    """Get common template context with additional values"""
    context = {"request": request}
    context.update(kwargs)
    return context

async def get_status_data_with_tailwind_classes(apk_type: str = "google"):
    """Enhanced version of get_status_data that adds Tailwind CSS-specific class information"""
    data = await get_status_data(apk_type)
    
    for device in data["devices"]:
        device["adb_status_class"] = "text-green-500" if device["status"] else "text-red-500"
        device["alive_status_class"] = "text-green-500" if device["is_alive"] else "text-red-500"
        device["control_class"] = "bg-green-900/50 text-green-400" if device["control_enabled"] else "bg-gray-800 text-gray-400"
        
        # Add class for devices in update process
        if device.get("in_update", False):
            device["update_class"] = "bg-blue-900/30 text-blue-400 border-blue-700"
            device["status_badge"] = f"Updating: {device['update_info']}"
        elif not device["status"]:
            device["update_class"] = "bg-gray-800 text-gray-400"
            device["status_badge"] = "Offline"
        elif not device["is_alive"]:
            device["update_class"] = "bg-red-900/30 text-red-400 border-red-700"
            device["status_badge"] = "API Offline"
        else:
            device["update_class"] = "bg-green-900/30 text-green-400 border-green-700"
            device["status_badge"] = "Online"
    
    data["pif_auto_update_class"] = "bg-green-900/30 text-green-400 border-green-700" if data["pif_auto_update_enabled"] else "bg-red-900/30 text-red-400 border-red-700"
    data["pogo_auto_update_class"] = "bg-green-900/30 text-green-400 border-green-700" if data["pogo_auto_update_enabled"] else "bg-red-900/30 text-red-400 border-red-700"
    
    return data

# FastAPI Initialization
async def startup_apk_and_key_check():
    """
    Runs the initial ADB key sync and PoGo APK freshness check/download in
    the background, off the event loop. These used to run synchronously
    before lifespan() yielded, which meant Uvicorn could not finish its
    startup event - and would refuse every connection outright - until both
    completed. A slow/unreachable APK mirror could stall this for a long
    time. Now the server becomes reachable immediately, and this check
    happens in parallel.
    """
    loop = asyncio.get_event_loop()
    await loop.run_in_executor(None, sync_system_adb_key)
    await run_apk_check_and_notify()

@asynccontextmanager
async def lifespan(app: FastAPI):
    # Initialize ADB connection pool
    adb_pool.cleanup_connections()
    
    # Run ADB key sync + APK freshness check in the background instead of
    # blocking startup (see startup_apk_and_key_check docstring)
    asyncio.create_task(startup_apk_and_key_check())
    
    # Start background tasks
    asyncio.create_task(vps_monitor_task())
    asyncio.create_task(update_api_status())
    asyncio.create_task(workers_live_task())
    asyncio.create_task(scheduled_update_task())
    asyncio.create_task(mapworld_update_task())
    
    # Start optimized background tasks
    asyncio.create_task(optimized_module_update_task())
    asyncio.create_task(optimized_pogo_update_task())
    asyncio.create_task(optimized_device_monitoring())
    asyncio.create_task(start_discord_bot())
    asyncio.create_task(notify_rotomina_started())
    yield
    # Shutdown (Ctrl+C, docker stop, systemctl stop...): a hard kill (SIGKILL,
    # crash, power loss) never reaches this point
    try:
        await asyncio.wait_for(notify_rotomina_stopped(), timeout=10)
    except Exception as e:
        log(f"Shutdown notification failed: {e}", None, "ERROR")

app = FastAPI(lifespan=lifespan)
app.add_middleware(SessionMiddleware, secret_key="CHANGE_ME_TO_A_SECURE_KEY")
app.mount("/static", StaticFiles(directory=str(BASE_DIR / "static")), name="static")
templates = Jinja2Templates(directory=str(BASE_DIR / "templates"))

# Add template filters and globals
templates.env.filters['format_memory'] = format_memory

templates.env.globals.update({
    'check_adb_connection': check_adb_connection,
    'get_device_display_name': lambda ip: get_device_details(ip)["display_name"],
    'get_available_versions': get_available_versions
})

# Discord Bot Endpoints
@app.get("/discord-bot/status")
async def discord_bot_status_endpoint(request: Request):
    if redirect := require_login(request):
        return redirect
    if not DISCORD_BOT_AVAILABLE:
        return JSONResponse({"status": "not_installed", "error": DISCORD_IMPORT_ERROR, "python_path": sys.executable})
    cfg = load_config()
    if not cfg.get("discord_bot_token", "").strip():
        return JSONResponse({"status": "no_token"})
    if _discord_bot_client is None:
        return JSONResponse({"status": "offline"})
    if not _discord_bot_client.is_ready():
        return JSONResponse({"status": "connecting"})
    return JSONResponse({"status": "online", "username": str(_discord_bot_client.user)})


@app.post("/discord-bot/restart")
async def discord_bot_restart_endpoint(request: Request):
    if redirect := require_login(request):
        return redirect
    global _discord_bot_client
    if _discord_bot_client is not None:
        await _discord_bot_client.close()
        _discord_bot_client = None
    asyncio.create_task(start_discord_bot())
    return JSONResponse({"status": "restarting"})


# WebSocket Routes
@app.websocket("/ws/status")
async def websocket_endpoint(websocket: WebSocket):
    """Optimized WebSocket endpoint with connection pooling"""
    await ws_manager.connect(websocket)
    
    try:
        while True:
            # Receive message with timeout
            try:
                message = await asyncio.wait_for(websocket.receive_text(), timeout=30.0)
                
                # Handle different message types
                if message == "refresh":
                    # Send current status without creating new connection
                    status_data = await get_status_data()
                    await websocket.send_json(status_data)
                    
                elif message == "ping":
                    await websocket.send_text("pong")
                    
                else:
                    # Unknown message, log and continue
                    log(f"Unknown WebSocket message: {message}", None, "DEBUG")
                    
                    # Refresh specific device data
                    device_ip = message.split(":", 1)[1]
                    if device_ip:
                        # Force version refresh for this device
                        version_manager.mark_for_refresh(device_ip)
                        # Update status data
                        status_data = await get_status_data()
                        await websocket.send_json(status_data)
                
                # Wait a bit to avoid overloading
                await asyncio.sleep(0.1)
            except asyncio.TimeoutError:
                # Keep connection alive with ping-pong
                await asyncio.sleep(1)
    except WebSocketDisconnect:
        ws_manager.disconnect(websocket)
    except Exception as e:
        log(f"WebSocket error: {e}", None, "ERROR")
        ws_manager.disconnect(websocket)

# Regular Routes
@app.get("/", response_class=HTMLResponse)
def root(request: Request):
    if is_logged_in(request):
        return RedirectResponse(url="/status")
    return RedirectResponse(url="/login")

@app.get("/login", response_class=HTMLResponse)
def login_page(request: Request):
    if needs_setup():
        return templates.TemplateResponse(request, "login.html", {"setup_mode": True})
    return templates.TemplateResponse(request, "login.html")

@app.post("/login", response_class=HTMLResponse)
def login_action(request: Request, username: str = Form(...), password: str = Form(...)):
    config = load_config()
    for user in config.get("users", []):
        if user["username"] == username and user["password"] == password:
            request.session["logged_in"] = True
            request.session["username"] = username
            
            # Add HX-Redirect header for HTMX requests
            response = RedirectResponse(url="/status", status_code=303)
            response.headers["HX-Redirect"] = "/status"
            return response
    
    # For HTMX requests, return a partial with error
    if is_htmx_request(request):
        error_message = """
        <div class="bg-red-900/50 border border-red-800 text-red-100 px-4 py-3 rounded mb-4" role="alert">
            <svg xmlns="http://www.w3.org/2000/svg" class="h-5 w-5 inline mr-1" fill="none" viewBox="0 0 24 24" stroke="currentColor">
                <path stroke-linecap="round" stroke-linejoin="round" stroke-width="2" d="M12 9v2m0 4h.01m-6.938 4h13.856c1.54 0 2.502-1.667 1.732-3L13.732 4c-.77-1.333-2.694-1.333-3.464 0L3.34 16c-.77 1.333.192 3 1.732 3z" />
            </svg>
            Invalid credentials
        </div>
        """
        return HTMLResponse(content=error_message)
    
    # Regular form submission
    return templates.TemplateResponse(request, "login.html", {
        "error": "Invalid credentials"
    })

@app.post("/setup")
def setup_action(request: Request, username: str = Form(...), password: str = Form(...), password_confirm: str = Form(...)):
    if not needs_setup():
        raise HTTPException(status_code=403, detail="Setup already completed")

    errors = []
    if not username.strip():
        errors.append("Username is required")
    if len(password) < 4:
        errors.append("Password must be at least 4 characters")
    if password != password_confirm:
        errors.append("Passwords do not match")

    if errors:
        return templates.TemplateResponse(request, "login.html", {
            "setup_mode": True,
            "error": ". ".join(errors)
        })

    config = load_config()
    config["users"].append({"username": username.strip(), "password": password})
    save_config(config)

    request.session["logged_in"] = True
    request.session["username"] = username.strip()
    log(f"Initial admin account '{username.strip()}' created via setup wizard", None, "CONFIG")
    return RedirectResponse(url="/status", status_code=303)

@app.get("/logout")
def logout_action(request: Request):
    request.session.clear()
    return RedirectResponse(url="/login")

@app.get("/status", response_class=HTMLResponse)
async def status_page(request: Request, apk_type: str = "google"):
    if redirect := require_login(request):
        return redirect

    config = load_config()
    devices = []

    # Validate apk_type parameter
    if apk_type not in ("google", "samsung"):
        apk_type = "google"

    # Check if token is valid - get device_token (main field)
    token_valid = False
    device_token = config.get("device_token", "")

    if device_token:
        try:
            is_valid, message = await validate_device_token(device_token)
            token_valid = is_valid
            log(f"Token validation result in status: {is_valid}, message: {message}", None, "CONFIG")
        except Exception as e:
            log(f"Error validating token in status: {e}", None, "ERROR")
            token_valid = False
    
    # Get local PoGo versions from local APK directories only
    log(f"Status page requested with apk_type={apk_type}", None, "DEBUG")
    versions = get_available_local_versions("all")
    pogo_latest = versions.get("latest", {}).get("version", "N/A")
    pogo_previous = versions.get("previous", {}).get("version", "N/A")
    
    for dev in config["devices"]:
        ip = dev["ip"]
        status = device_status_cache.get(ip, {})
        details = get_device_details(ip)
        
        default_status = {
            "is_alive": False,
            "mem_free": 0,
            "last_update": 0
        }
        status = {**default_status, **status}
        
        # Check if device is in update process
        in_update = False
        update_info = ""
        formatted_ip = format_device_id(ip)
        if formatted_ip in devices_in_update and devices_in_update[formatted_ip]["in_update"]:
            in_update = True
            update_type = devices_in_update[formatted_ip]["update_type"]
            update_duration = int(time.time() - devices_in_update[formatted_ip]["started_at"])
            update_info = f"{update_type} ({update_duration}s)"
        
        mem_free_value = status.get("mem_free", 0)
        
        devices.append({
            "display_name": details.get("display_name", ip.split(":")[0]),
            "ip": ip,
            # Use the cached ADB status (kept fresh by the background monitoring
            # task) instead of calling check_adb_connection() live here. That
            # call is a blocking subprocess call with retries and can take
            # 30s+ per device - running it inline in this async route handler
            # blocked the entire event loop (all requests, WebSocket updates,
            # background tasks) for every /status page load.
            "status": status.get("adb_status", False),
            "is_alive": status["is_alive"],
            "pogo": details.get("pogo_version", "N/A"),
            "pogo_type": pogo_type_of_device(dev),
            "mitm": details.get("mitm_version", "N/A"),
            "module": details.get("module_version", "N/A"),
            "mem_free": mem_free_value,
            "last_update": status["last_update"],
            "control_enabled": dev.get("control_enabled", False),
            "in_update": in_update,
            "update_info": update_info
        })
    
    return templates.TemplateResponse(request, "status.html", {
        "username": request.session.get("username", ""),
        "devices": devices,
        "config": config,
        "token_valid": token_valid,
        "now": time.time(),
        "pogo_latest": pogo_latest,
        "pogo_previous": pogo_previous,
        "apk_type": apk_type
    })

@app.get("/settings", response_class=HTMLResponse)
async def settings_page(request: Request):
    if redirect := require_login(request):
        return redirect

    config = load_config()

    # Check if token is valid - get device_token (main field)
    token_valid = False
    device_token = config.get("device_token", "")

    if device_token:
        try:
            is_valid, message = await validate_device_token(device_token)
            token_valid = is_valid
            log(f"Token validation result: {is_valid}, message: {message}", None, "CONFIG")
        except Exception as e:
            log(f"Error validating token in settings: {e}", None, "ERROR")
            token_valid = False
    
    return templates.TemplateResponse(request, "settings.html", {
        "config": config,
        "token_valid": token_valid,
        "vps_status": vps_manager.status()
    })

@app.get("/api/vps-status")
async def api_vps_status(request: Request):
    """Selected VPS mode, active server and health of both servers"""
    if not is_logged_in(request):
        return JSONResponse({"error": "Not authenticated"}, status_code=401)
    return vps_manager.status()

@app.get("/api/vps-token-status")
async def api_vps_token_status(request: Request, refresh: bool = False):
    """Device token status on each server"""
    if not is_logged_in(request):
        return JSONResponse({"error": "Not authenticated"}, status_code=401)
    return await get_vps_token_status(refresh)

@app.post("/settings/save-vps-mode")
async def settings_save_vps_mode(request: Request, background_tasks: BackgroundTasks, vps_mode: str = Form(...)):
    """Saves the VPS mode; it applies from the next request, without restart"""
    if not is_logged_in(request):
        return JSONResponse({"error": "Not authenticated"}, status_code=401)
    if vps_mode not in VPS_MODES:
        return JSONResponse({"error": "Invalid VPS mode"}, status_code=400)
    vps_manager.set_mode(vps_mode)
    # Refresh the health of both servers after answering, the page polls the result
    background_tasks.add_task(vps_manager.check)
    return vps_manager.status()

@app.post("/settings/save-api", response_class=HTMLResponse)
def settings_save_api(
    request: Request,
    rotomApiUrl: str = Form(""),
    rotomApiUser: str = Form(""),
    rotomApiPass: str = Form(""),
):
    if redirect := require_login(request):
        return redirect

    config = load_config()
    config.update({
        "rotomApiUrl": rotomApiUrl,
        "rotomApiUser": rotomApiUser,
        "rotomApiPass": rotomApiPass,
    })

    save_config(config)
    log(f"API settings saved successfully", None, "CONFIG")

    return RedirectResponse(url="/settings?success=API settings saved", status_code=302)

@app.post("/settings/save-discord", response_class=HTMLResponse)
def settings_save_discord(
    request: Request,
    discord_webhook_url: str = Form(""),
    discord_bot_token: str = Form(""),
    discord_bot_channel_id: str = Form(""),
    discord_bot_role_id: str = Form(""),
    discord_bot_notify_channel_id: str = Form(""),
):
    if redirect := require_login(request):
        return redirect

    config = load_config()
    config.update({
        "discord_webhook_url": discord_webhook_url,
        "discord_bot_token": discord_bot_token,
        "discord_bot_channel_id": discord_bot_channel_id,
        "discord_bot_role_id": discord_bot_role_id,
        "discord_bot_notify_channel_id": discord_bot_notify_channel_id,
    })

    save_config(config)
    log(f"Discord settings saved successfully", None, "CONFIG")

    return RedirectResponse(url="/settings?success=Discord settings saved", status_code=302)

@app.post("/settings/save-device-token", response_class=HTMLResponse)
async def save_device_token(request: Request, device_token: str = Form("")):
    """Saves the device token to config.json after validation"""
    log(f"DEBUG: save_device_token called with token '{device_token[:20]}...'", None, "CONFIG")
    if redirect := require_login(request):
        log(f"DEBUG: require_login returned redirect", None, "CONFIG")
        return redirect
    
    token = device_token.strip()
    
    # Validate token if provided
    if token:
        try:
            is_valid, message = await validate_device_token(token, bypass_cache=True)
            if not is_valid:
                log(f"Token validation failed: {message}", None, "ERROR")
                return RedirectResponse(url=f"/settings?error=Invalid token: {message}", status_code=302)
            log(f"Token validation successful: {message}", None, "CONFIG")
        except Exception as e:
            log(f"Error validating token: {e}", None, "ERROR")
            return RedirectResponse(url=f"/settings?error=Token validation error: {e}", status_code=302)
    
    # Save token to config and distribute to ALL devices
    config = load_config()
    config["device_token"] = token

    devices = config.get("devices", [])
    if devices:
        for i, device in enumerate(devices):
            if "furtif_config" not in device:
                device["furtif_config"] = {}
            device["furtif_config"]["DiscordData"] = token
        log(f"Token saved and auto-distributed to {len(devices)} device(s)", None, "CONFIG")
        save_config(config)
    else:
        log("No devices found to save DiscordData", None, "ERROR")
        return RedirectResponse(url="/settings?error=No devices found to save token", status_code=302)
    
    log(f"Device token saved ({len(token)} chars)", None, "CONFIG")
    
    if token:
        return RedirectResponse(url="/settings?success=Device token validated and saved successfully", status_code=302)
    else:
        return RedirectResponse(url="/settings?success=Device token cleared", status_code=302)

@app.get("/devices/rotom-config")
def get_device_rotom_config(request: Request, ip: str = ""):
    """Returns the current Rotom/Furtif config for a device.
    Reads live from the device via ADB; falls back to the stored config on error."""
    if require_login(request):
        return JSONResponse({"error": "Unauthorized"}, status_code=401)

    config = load_config()
    target_device = next((d for d in config.get("devices", []) if d["ip"] == ip), None)
    if not target_device:
        return JSONResponse({"error": "Device not found"}, status_code=404)

    live_config = read_device_furtif_config(ip)
    if live_config:
        if "furtif_config" not in target_device:
            target_device["furtif_config"] = {}
        target_device["furtif_config"].update(live_config)
        save_config(config)
        return JSONResponse(live_config)

    return JSONResponse(target_device.get("furtif_config", {}))

@app.post("/devices/save-rotom-config", response_class=HTMLResponse)
def save_device_rotom_config(
    request: Request,
    device_ip: str = Form(""),
    IsRotomMode: str = Form("off"),
    RotomSecret: str = Form(""),
    RotomURL: str = Form(""),
    RotomDeviceName: str = Form(""),
    RotomDelayLoader: int = Form(20),
    RotomMaxWorkers: int = Form(8),
    RotomTryAutoStart: str = Form("off"),
    RotomRpcJailMode: str = Form("off"),
    RotomCheckPgoForced: str = Form("off"),
    RotomUsesCmds: str = Form("off"),
    RotomIgnoreUnity: str = Form("off"),
    RotomUseRealPublicIp: str = Form("off"),
    PackageName: str = Form("com.nianticlabs.pokemongo"),
    DeviceMode: str = Form("spawn"),
    AttachDelay: int = Form(5),
    restart_device: str = Form("off"),
):
    if redirect := require_login(request):
        return redirect

    # Server-side validation
    RotomDelayLoader = max(3, min(30, RotomDelayLoader))
    RotomMaxWorkers = max(1, min(250, RotomMaxWorkers))
    AttachDelay = max(1, min(30, AttachDelay))
    if PackageName not in ("com.nianticlabs.pokemongo", "com.nianticlabs.pokemongo.ares"):
        PackageName = "com.nianticlabs.pokemongo"

    # Determine AttachOrSpawn from DeviceMode
    AttachOrSpawn = DeviceMode == "attach"

    config = load_config()
    target_device = None
    for device in config.get("devices", []):
        if device["ip"] == device_ip:
            target_device = device
            break

    if not target_device:
        return RedirectResponse(url="/settings?error=Device not found", status_code=302)

    rotom_fields = {
        "IsRotomMode": IsRotomMode == "on",
        "RotomSecret": RotomSecret,
        "RotomURL": RotomURL,
        "RotomDeviceName": RotomDeviceName,
        "RotomDelayLoader": RotomDelayLoader,
        "RotomMaxWorkers": RotomMaxWorkers,
        "RotomTryAutoStart": RotomTryAutoStart == "on",
        "RotomRpcJailMode": RotomRpcJailMode == "on",
        "RotomCheckPgoForced": RotomCheckPgoForced == "on",
        "RotomUsesCmds": RotomUsesCmds == "on",
        "RotomIgnoreUnity": RotomIgnoreUnity == "on",
        "RotomUseRealPublicIp": RotomUseRealPublicIp == "on",
        "PackageName": PackageName,
        "AttachOrSpawn": AttachOrSpawn,
        "AttachDelay": AttachDelay,
    }

    if "furtif_config" not in target_device:
        target_device["furtif_config"] = {}
    target_device["furtif_config"].update(rotom_fields)

    save_config(config)
    log(f"Rotom config saved for device {device_ip}", None, "CONFIG")

    success, error_msg = write_device_furtif_config(device_ip, rotom_fields)
    
    # Restart device if checkbox is checked
    if restart_device == "on":
        if IsRotomMode == "on":
            log(f"Restarting apps after config save (Rotom mode)", None, "CONFIG")
            try:
                device_id = format_device_id(device_ip)
                control_enabled = target_device.get("control_enabled", False)
                async def restart_apps_task():
                    await optimized_app_start(device_id, control_enabled)
                import threading
                threading.Thread(target=lambda: asyncio.run(restart_apps_task())).start()
                restart_msg = " and apps restart triggered"
            except Exception as e:
                log(f"Failed to restart apps {device_ip}: {e}", None, "ERROR")
                restart_msg = " (apps restart failed)"
        else:
            log(f"Killing all apps after config save (not Rotom mode)", None, "CONFIG")
            try:
                device_id = format_device_id(device_ip)
                # Kill both POGO and MapWorld using adb commands directly
                pogo_package = get_device_package_name(device_id)
                kill_cmd = f"am force-stop {pogo_package}; am force-stop com.github.furtif.furtifformaps"
                adb_pool.execute_command(device_id, ["adb", "shell", kill_cmd])
                restart_msg = " and all apps killed"
            except Exception as e:
                log(f"Failed to kill apps {device_ip}: {e}", None, "ERROR")
                restart_msg = " (apps kill failed)"
    else:
        restart_msg = ""
    
    if success:
        return RedirectResponse(url=f"/settings?success=Rotom config saved and pushed to device{restart_msg}", status_code=302)
    else:
        log(f"Failed to push rotom config to device {device_ip}: {error_msg}", None, "ERROR")
        encoded_error = error_msg.replace("&", "%26").replace("=", "%3D")
        return RedirectResponse(url=f"/settings?success=Rotom config saved (ADB push failed: {encoded_error})", status_code=302)

@app.post("/devices/add")
async def add_device(request: Request, new_ip: str = Form(...)):
    if redirect := require_login(request):
        return redirect

    device_id = format_device_id(new_ip.strip())
    log(f"Adding device", device_id, "CONFIG")

    config = load_config()
    if not any(dev["ip"] == device_id for dev in config["devices"]):
        if ":" in device_id:
            display_name = device_id.split(":")[0]
        else:
            display_name = f"Device-{device_id[-4:]}" if len(device_id) > 4 else device_id

        config["devices"].append({
            "ip": device_id,
            "display_name": display_name,
            "control_enabled": False,
            "memory_threshold": 200,
            "pogo_version": "N/A",
            "mitm_version": "N/A",
            "module_version": "N/A"
        })
        save_config(config)

    # Start automatic device setup pipeline
    setup_id = str(uuid4())
    device_setup_tasks[setup_id] = {
        "device_id": device_id,
        "step": "pending",
        "step_label": "Starting setup...",
        "progress": 0,
        "error": None,
        "needs_auth": False,
        "completed": False,
        "results": {}
    }
    asyncio.create_task(run_device_setup(setup_id, device_id))

    return JSONResponse({"setup_id": setup_id, "device_id": device_id})


@app.get("/devices/setup-status/{setup_id}")
def get_setup_status(setup_id: str):
    task = device_setup_tasks.get(setup_id)
    if not task:
        return JSONResponse({"error": "Setup not found"}, status_code=404)
    return JSONResponse(task)


@app.post("/devices/setup-retry-auth/{setup_id}")
async def retry_setup_auth(setup_id: str):
    task = device_setup_tasks.get(setup_id)
    if not task:
        return JSONResponse({"error": "Setup not found"}, status_code=404)

    task["needs_auth"] = False
    task["error"] = None
    task["step_label"] = "Retrying ADB connection..."
    task["progress"] = 5

    # Clear ADB cache so fresh connection attempt is made
    check_adb_connection.cache_clear()

    device_id = task["device_id"]
    asyncio.create_task(run_device_setup_from_step(setup_id, device_id, "adb_connect"))

    return JSONResponse({"status": "retry_started"})

@app.post("/devices/remove", response_class=HTMLResponse)
def remove_devices(request: Request, devices: List[str] = Form(...)):
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    config["devices"] = [dev for dev in config["devices"] if dev["ip"] not in devices]
    save_config(config)
    
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/clear-cache")
def clear_cache(device_ip: Optional[str] = None):
    """Clear cache with optional device-specific targeting"""
    if device_ip:
        if ":" not in device_ip:
            device_ip = f"{device_ip}:5555"
            
        # Force version refresh
        version_manager.mark_for_refresh(device_ip)
        check_adb_connection.cache_clear()
        return {"status": f"Cache successfully cleared for {device_ip}"}
    else:
        # Clear all caches
        check_adb_connection.cache_clear()
        get_available_versions.cache_clear()
        return {"status": "Cache successfully cleared"}

@app.post("/devices/toggle-control", response_class=HTMLResponse)
def toggle_device_control(request: Request, device_ip: str = Form(...), control_enabled: Optional[str] = Form(None)):
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    for device in config["devices"]:
        if device["ip"] == device_ip:
            device["control_enabled"] = control_enabled is not None
            break
    
    save_config(config)
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/devices/update-threshold", response_class=HTMLResponse)
def update_memory_threshold(request: Request, device_ip: str = Form(...), memory_threshold: int = Form(...)):
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    for device in config["devices"]:
        if device["ip"] == device_ip:
            device["memory_threshold"] = max(100, min(1000, memory_threshold))  # Constrain between 100-1000
            break
    
    save_config(config)
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/pif/device-update", response_class=HTMLResponse)
async def pif_device_update(request: Request, device_ip: str = Form(...), version: str = Form(...), module_type: str = Form("fork"), source_repo: str = Form("")):
    global update_in_progress, current_progress

    device_id = format_device_id(device_ip)
    
    if redirect := require_login(request):
        return redirect
    
    try:
        update_in_progress = True
        update_progress(10)
        
        versions = await fetch_available_module_versions()
        update_progress(20)
        
        target_version = None
        for ver in versions:
            if (ver["version"] == version and ver["module_type"] == module_type
                    and (not source_repo or ver["source_repo"] == source_repo)):
                target_version = ver
                break
        
        if not target_version:
            update_in_progress = False
            current_progress = 0
            return RedirectResponse(url=f"/status?error=Module version {version} not found", status_code=302)
        
        update_progress(30)
        
        update_progress(40)
        module_file = await download_module_version(target_version)
        update_progress(50)
        
        if not module_file:
            update_in_progress = False
            current_progress = 0
            return RedirectResponse(url=f"/status?error=Failed to download module version", status_code=302)
        
        update_progress(60)
        
        success = await install_module_with_progress(device_ip, module_file)
        
        if success:
            return RedirectResponse(url="/status?success=Module update completed", status_code=302)
        else:
            return RedirectResponse(url="/status?error=Module update failed", status_code=302)
            
    except Exception as e:
        log(f"Error updating to module version {version}: {str(e)}", device_ip, "ERROR")
        update_in_progress = False
        current_progress = 0
        return RedirectResponse(url="/status?error=Module update failed", status_code=302)

@app.post("/mitm/device-update")
async def mitm_device_update(request: Request, device_ip: str = Form(...), version: str = Form(...), apk_path: str = Form(...)):
    if redirect := require_login(request):
        return redirect

    device_id = format_device_id(device_ip)

    try:
        apk_file = Path(apk_path)
        if not apk_file.exists():
            return {"success": False, "error": f"APK file not found: {apk_path}"}

        log(f"Installing MITM version {version} on device {device_id}", device_id, "UPDATE")

        # Stop MapWorld
        await stop_apps(device_id, stop_pogo=False, stop_mapworld=True)

        # Install the MITM APK
        install_cmd = f'adb -s {device_id} install -r "{apk_file}"'
        result = subprocess.run(install_cmd, shell=True, capture_output=True, text=True, timeout=TimeoutConfig.LONG)

        if result.returncode == 0:
            log(f"MITM version {version} installed successfully on device {device_id}", device_id, "UPDATE")
            await notify_update_installed(_device_name(device_id), device_id, "MITM", version)
            return {"success": True, "message": f"MITM updated to v{version}"}
        else:
            log(f"Failed to install MITM version {version}: {result.stderr}", device_id, "ERROR")
            await notify_update_failed(_device_name(device_id), device_id, f"MITM {version}",
                                       (result.stderr or result.stdout or "adb install failed").strip()[:300])
            return {"success": False, "error": result.stderr}

    except Exception as e:
        log(f"Error updating MITM on device {device_id}: {str(e)}", device_id, "ERROR")
        await notify_update_failed(_device_name(device_id), device_id, "MITM", str(e))
        return {"success": False, "error": str(e)}


@app.post("/pogo/device-update", response_class=HTMLResponse)
async def pogo_device_update(request: Request, device_ip: str = Form(...), version: str = Form(...), apk_type: str = Form("google")):
    if redirect := require_login(request):
        return redirect

    # Validate apk_type
    if apk_type not in ("google", "samsung"):
        apk_type = "google"

    device_id = format_device_id(device_ip)
    versions = get_available_versions(apk_type)
    target_version = None
    
    for version_type in ["latest", "previous"]:
        if version_type in versions and versions[version_type].get("version") == version:
            target_version = versions[version_type]
    
    if not target_version and apk_type == "google":
        # For Google, try checking mirror
        try:
            response = httpx.get(
                f"{POGO_MIRROR_URL}/index.json",
                timeout=10
            )
            if response.status_code == 200:
                all_versions = response.json()
                for entry in all_versions:
                    if entry["arch"] == DEFAULT_ARCH and entry["version"].replace(".apkm", "") == version:
                        target_version = {
                            "version": version,
                            "filename": f"com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{version}.apkm",
                            "url": f"{POGO_MIRROR_URL}/apks/com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{version}.apkm",
                            "arch": DEFAULT_ARCH,
                            "apk_type": "google"
                        }
                        break
        except Exception as e:
            log(f"Error checking all versions: {str(e)}", None, "ERROR")
    
    if not target_version:
        # Fallback: check for locally uploaded APK
        if apk_type == "samsung":
            local_filename = f"com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{version}.apk"
            local_path = S_APK_DIR / local_filename
        else:
            local_filename = f"com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{version}.apkm"
            local_path = APK_DIR / local_filename
            
        if local_path.exists():
            target_version = {
                "version": version,
                "filename": local_filename,
                "arch": DEFAULT_ARCH,
                "apk_type": apk_type
            }
            log(f"Using locally uploaded {apk_type.upper()} APK for version {version}", None, "UPDATE")

    if not target_version:
        return RedirectResponse(url="/status?error=Version not found", status_code=302)

    global update_in_progress, current_progress
    try:
        update_in_progress = True
        current_progress = 0

        # Mark device and broadcast immediately so UI shows spinner
        mark_device_in_update(device_ip, "pogo")
        status_data = await get_status_data(apk_type)
        await ws_manager.broadcast(status_data)

        if apk_type == "samsung":
            # Samsung: direct .apk installation (no extraction needed)
            apk_file = S_APK_DIR / target_version["filename"]
            if not apk_file.exists():
                # Try to download if URL available
                if "url" in target_version and target_version["url"]:
                    apk_file = download_apk(target_version)
                else:
                    return RedirectResponse(url=f"/status?error=Samsung APK file not found locally for version {version}", status_code=302)
            
            success = await optimized_perform_installation(device_ip, apk_file, "samsung")
        else:
            # Google: extract .apkm and install
            apk_file = APK_DIR / target_version["filename"]
            if not apk_file.exists():
                apk_file = download_apk(target_version)

            specific_extract_dir = EXTRACT_DIR / target_version["version"]
            specific_extract_dir.mkdir(parents=True, exist_ok=True)
            unzip_apk(apk_file, specific_extract_dir)

            success = await optimized_perform_installation(device_ip, specific_extract_dir, "google")

        if success:
            return RedirectResponse(url="/status?success=Pokemon GO updated successfully", status_code=302)
        else:
            return RedirectResponse(url="/status?error=Update failed", status_code=302)
    except Exception as e:
        log(f"Error updating to version {version}: {str(e)}", device_ip, "ERROR")
        return RedirectResponse(url="/status?error=Update failed", status_code=302)
    finally:
        update_in_progress = False
        current_progress = 0

@app.post("/pogo/update", response_class=HTMLResponse)
async def pogo_update(request: Request, apk_type: str = Form("google")):
    if redirect := require_login(request):
        return redirect
    
    # Validate apk_type
    if apk_type not in ("google", "samsung"):
        apk_type = "google"
    
    config = load_config()
    # Only devices of the selected type: a Google APK never goes to a Samsung device or vice versa
    device_ips = [dev["ip"] for dev in config.get("devices", []) if pogo_type_of_device(dev) == apk_type]
    if not device_ips:
        return RedirectResponse(url=f"/status?error=No {apk_type} devices found", status_code=302)
    
    versions = get_available_versions(apk_type)
    if not versions or not versions.get("latest"):
        return RedirectResponse(url=f"/status?error=No {apk_type} versions found", status_code=302)
    
    entry = versions["latest"]
    
    if apk_type == "samsung":
        # Samsung: direct .apk installation
        apk_file = S_APK_DIR / entry["filename"]
        if not apk_file.exists():
            if "url" in entry and entry["url"]:
                apk_file = download_apk(entry)
            else:
                return RedirectResponse(url=f"/status?error=Samsung APK not found locally for version {entry['version']}", status_code=302)
        
        # Install directly without extraction
        for device_ip in device_ips:
            await optimized_perform_installation(device_ip, apk_file, "samsung")
    else:
        # Google: extract .apkm and install
        apk_file = APK_DIR / entry["filename"]
        if not apk_file.exists():
            apk_file = download_apk(entry)
        
        version_extract_dir = EXTRACT_DIR / entry["version"]
        unzip_apk(apk_file, version_extract_dir)
        
        await perform_installations(device_ips, version_extract_dir, "google")
    
    return RedirectResponse(url="/status", status_code=302)

MAX_APK_UPLOAD_SIZE = 300 * 1024 * 1024  # 300 MB

@app.post("/pogo/upload-apk")
async def upload_pogo_apk(request: Request, file: UploadFile = File(...)):
    """Upload a .apkm (Google) or .apk (Samsung) file manually as fallback"""
    if redirect := require_login(request):
        return redirect

    if not file.filename:
        return JSONResponse(status_code=400, content={"success": False, "error": "No file provided"})
    
    filename_lower = file.filename.lower()
    is_apkm = filename_lower.endswith('.apkm')
    is_apk = filename_lower.endswith('.apk')
    
    if not (is_apkm or is_apk):
        return JSONResponse(status_code=400, content={"success": False, "error": "Only .apkm (Google) or .apk (Samsung) files are accepted"})

    try:
        content = await file.read()
        if len(content) > MAX_APK_UPLOAD_SIZE:
            return JSONResponse(status_code=400, content={"success": False, "error": f"File too large. Maximum size is {MAX_APK_UPLOAD_SIZE // (1024*1024)}MB"})
        if len(content) < 1024:
            return JSONResponse(status_code=400, content={"success": False, "error": "File is too small to be a valid APK"})
    except Exception as e:
        return JSONResponse(status_code=500, content={"success": False, "error": f"Failed to read uploaded file: {str(e)}"})

    # Determine target directory and type
    if is_apkm:
        target_dir = APK_DIR
        apk_type = "google"
        type_label = "G"
        ext = "apkm"
    else:
        target_dir = S_APK_DIR
        apk_type = "samsung"
        type_label = "S"
        ext = "apk"
    
    target_dir.mkdir(parents=True, exist_ok=True)
    temp_path = target_dir / f"_upload_temp_{uuid4().hex}.{ext}"

    try:
        with open(temp_path, "wb") as f:
            f.write(content)

        # Validate based on file type
        if is_apkm:
            try:
                with zipfile.ZipFile(temp_path, 'r') as zf:
                    apk_files = [f for f in zf.namelist() if f.endswith('.apk')]
                    if not apk_files:
                        return JSONResponse(status_code=400, content={"success": False, "error": "Invalid .apkm file: no .apk files found inside the archive"})
            except zipfile.BadZipFile:
                return JSONResponse(status_code=400, content={"success": False, "error": "Invalid file: not a valid ZIP/APKM archive"})
            
            try:
                version = extract_pogo_version_from_apkm(temp_path)
                log(f"Extracted version {version} from uploaded APKM", None, "UPDATE")
            except Exception as e:
                return JSONResponse(status_code=400, content={"success": False, "error": f"Could not extract version from APKM: {str(e)}"})
        else:
            # For Samsung APK, try to extract version from filename or use generic pattern
            version_match = re.search(r'(\d+\.\d+\.\d+)', file.filename)
            if version_match:
                version = version_match.group(1)
            else:
                return JSONResponse(status_code=400, content={"success": False, "error": "Could not extract version from APK filename. Format should be: com.nianticlabs.pokemongo_<arch>_<version>.apk"})

        target_filename = f"com.nianticlabs.pokemongo_{DEFAULT_ARCH}_{version}.{ext}"
        target_path = target_dir / target_filename

        if target_path.exists():
            temp_path.unlink(missing_ok=True)
            return JSONResponse(content={"success": True, "version": version, "apk_type": apk_type, "message": f"Version {version} ({type_label}) is already available", "already_exists": True})

        shutil.move(str(temp_path), str(target_path))
        log(f"Saved uploaded {type_label} APK as {target_filename}", None, "UPDATE")

        # Only extract for Google/APKM files
        if is_apkm:
            extract_dir = EXTRACT_DIR / version
            try:
                unzip_apk(target_path, extract_dir)
                log(f"Extracted uploaded APKM to {extract_dir}", None, "UPDATE")
            except Exception as e:
                log(f"Warning: Failed to pre-extract uploaded APKM: {e}", None, "WARNING")

        get_available_versions.cache_clear()

        try:
            status_data = await get_status_data()
            await ws_manager.broadcast(status_data)
        except Exception:
            pass

        return JSONResponse(content={"success": True, "version": version, "apk_type": apk_type, "filename": target_filename, "message": f"Version {version} ({type_label}) uploaded and ready for installation"})

    except Exception as e:
        log(f"APK upload error: {str(e)}", None, "ERROR")
        return JSONResponse(status_code=500, content={"success": False, "error": f"Upload failed: {str(e)}"})
    finally:
        if temp_path.exists():
            temp_path.unlink(missing_ok=True)

@app.get("/api/pogo-local-versions")
async def get_local_pogo_versions(request: Request, apk_type: str = "all"):
    """Returns list of locally available PoGO APK versions (Google APKM or Samsung APK)"""
    if redirect := require_login(request):
        return redirect

    versions = []

    # Get Google/APKM versions
    if apk_type in ("all", "google"):
        APK_DIR.mkdir(parents=True, exist_ok=True)
        for apkm_file in APK_DIR.glob("com.nianticlabs.pokemongo_*.apkm"):
            match = re.search(r'com\.nianticlabs\.pokemongo_[^_]+_(.+)\.apkm', apkm_file.name)
            if match:
                version = match.group(1)
                size_mb = round(apkm_file.stat().st_size / (1024 * 1024), 1)
                versions.append({
                    "version": version,
                    "filename": apkm_file.name,
                    "size_mb": size_mb,
                    "apk_type": "google",
                    "type_label": "G"
                })

    # Get Samsung/APK versions
    if apk_type in ("all", "samsung"):
        S_APK_DIR.mkdir(parents=True, exist_ok=True)
        for apk_file in S_APK_DIR.glob("com.nianticlabs.pokemongo_*.apk"):
            match = re.search(r'com\.nianticlabs\.pokemongo_[^_]+_(.+)\.apk', apk_file.name)
            if match:
                version = match.group(1)
                size_mb = round(apk_file.stat().st_size / (1024 * 1024), 1)
                versions.append({
                    "version": version,
                    "filename": apk_file.name,
                    "size_mb": size_mb,
                    "apk_type": "samsung",
                    "type_label": "S"
                })

    versions.sort(key=lambda x: [int(n) for n in x["version"].split(".")], reverse=True)
    return JSONResponse(content={"versions": versions})

@app.post("/settings/toggle-pif-autoupdate", response_class=HTMLResponse)
def toggle_pif_autoupdate(request: Request, enabled: Optional[str] = Form(None)):
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    config["pif_auto_update_enabled"] = enabled is not None
    save_config(config)
    
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/settings/toggle-pogo-autoupdate", response_class=HTMLResponse)
def toggle_pogo_autoupdate(request: Request, enabled: Optional[str] = Form(None)):
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    config["pogo_auto_update_enabled"] = enabled is not None
    save_config(config)
    
    return RedirectResponse(url="/settings", status_code=302)

@app.get("/api/module-sources")
def get_module_sources(request: Request):
    """Get all configured module sources"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}
    
    config = load_config()
    sources = config.get("pif_module_sources", [])
    return {"sources": sources}

@app.get("/api/module-releases")
async def api_module_releases(request: Request, repo: str):
    """Releases of one configured module source"""
    if not is_logged_in(request):
        return JSONResponse({"error": "Not authenticated"}, status_code=401)
    
    source = next((s for s in load_config().get("pif_module_sources", []) if s.get("repo") == repo), None)
    if not source:
        return JSONResponse({"error": "Unknown module source"}, status_code=404)
    
    releases, error = await get_source_releases(repo, source.get("name", repo))
    return {"releases": releases, "error": error}

def extract_repo_from_url(url_or_repo: str) -> str:
    """Extract owner/repo from a GitHub URL or return the input if already in correct format"""
    url_or_repo = re.split(r'[?#]', url_or_repo.strip())[0].rstrip("/")
    if url_or_repo.endswith(".git"):
        url_or_repo = url_or_repo[:-4]
    
    # If it's already in owner/repo format
    if "/" in url_or_repo and not url_or_repo.startswith("http") and len(url_or_repo.split("/")) == 2:
        return url_or_repo
    
    # Extract from GitHub URL
    if "github.com" in url_or_repo:
        # Remove protocol and domain
        parts = url_or_repo.replace("https://", "").replace("http://", "").split("/")
        # github.com/owner/repo/... -> owner/repo
        if len(parts) >= 3 and parts[0] == "github.com":
            return f"{parts[1]}/{parts[2]}"
    
    return url_or_repo  # Return as-is if we can't parse it

async def check_module_source(repo: str, source_name: str) -> Optional[str]:
    """Checks that the newest release of a repo is a PlayIntegrity module. Returns the problem, None if usable."""
    releases, error = await get_source_releases(repo, source_name)
    if error:
        return error
    if not releases:
        return "No release with a module ZIP found in this repository"
    module_path = await download_module_version(releases[0])
    if not module_path:
        return "The newest release could not be downloaded or is not a Magisk module"
    if read_module_zip_prop(module_path).get("id") not in PIF_MODULE_IDS:
        module_path.unlink(missing_ok=True)
        return "The newest release is not a PlayIntegrity module"
    return None

@app.post("/settings/add-module-source", response_class=HTMLResponse)
async def add_module_source(
    request: Request,
    source_name: str = Form(...),
    source_repo: str = Form(...)
):
    """Add a new module source"""
    if redirect := require_login(request):
        return redirect
    
    # Extract repo from URL if needed (handles both "owner/repo" and "https://github.com/owner/repo/...")
    repo = extract_repo_from_url(source_repo)
    
    # Validate repo format (owner/repo)
    if not re.fullmatch(r'[A-Za-z0-9-]+/[A-Za-z0-9._-]+', repo):
        return RedirectResponse(url="/settings?error=Invalid+repo+format.+Use+owner/repo", status_code=302)
    
    def already_exists(config):
        return any(s.get("repo", "").lower() == repo.lower() for s in config.get("pif_module_sources", []))
    
    if not already_exists(load_config()):
        if problem := await check_module_source(repo, source_name):
            log(f"Module source {repo} not added: {problem}", None, "CONFIG")
            return RedirectResponse(url=f"/settings?error={quote(f'{repo}: {problem}')}", status_code=302)
    
    # Read the config after the check, it can have changed meanwhile
    config = load_config()
    sources = config.get("pif_module_sources", [])
    if already_exists(config):
        return RedirectResponse(url="/settings?error=Repository+already+exists", status_code=302)
    
    new_source = {
        "name": source_name,
        "repo": repo,
        "enabled": True,
        "is_default": False
    }
    sources.append(new_source)
    config["pif_module_sources"] = sources
    save_config(config)
    
    # Clear cache to fetch from new source
    clear_github_api_cache()
    
    log(f"Added module source: {source_name} ({repo})", None, "CONFIG")
    return RedirectResponse(url=f"/settings?success={quote(f'Module source {source_name} added')}", status_code=302)

@app.post("/settings/delete-module-source", response_class=HTMLResponse)
def delete_module_source(request: Request, repo: str = Form(...)):
    """Delete a module source"""
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    sources = config.get("pif_module_sources", [])
    
    # Find and remove the source
    sources = [s for s in sources if s.get("repo") != repo]
    config["pif_module_sources"] = sources
    save_config(config)
    
    # Clear cache
    clear_github_api_cache()
    
    log(f"Deleted module source: {repo}", None, "CONFIG")
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/settings/toggle-module-source", response_class=HTMLResponse)
def toggle_module_source(request: Request, repo: str = Form(...), enabled: str = Form(...)):
    """Toggle a module source enabled/disabled"""
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    sources = config.get("pif_module_sources", [])
    
    for source in sources:
        if source.get("repo") == repo:
            source["enabled"] = enabled == "true"
            break
    
    config["pif_module_sources"] = sources
    save_config(config)
    
    # Clear cache
    clear_github_api_cache()
    
    log(f"Toggled module source {repo}: {enabled}", None, "CONFIG")
    return RedirectResponse(url="/settings", status_code=302)

# PoGO Source Management API
@app.get("/api/pogo-sources")
def get_pogo_sources(request: Request):
    """Get all configured PoGO sources"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}
    
    config = load_config()
    sources = config.get("pogo_sources", [])
    return {"sources": sources}

@app.post("/settings/add-pogo-source", response_class=HTMLResponse)
def add_pogo_source(
    request: Request,
    source_name: str = Form(...),
    source_type: str = Form(...),
    source_url: str = Form(""),
    source_repo: str = Form("")
):
    """Add a new PoGO source"""
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    sources = config.get("pogo_sources", [])
    
    # Validate based on type
    if source_type == "mirror":
        if not source_url:
            return RedirectResponse(url="/settings?error=URL+required+for+mirror", status_code=302)
        # Check if URL already exists
        if any(s.get("url") == source_url and s.get("type") == "mirror" for s in sources):
            return RedirectResponse(url="/settings?error=Mirror+URL+already+exists", status_code=302)
        repo = None
    elif source_type == "github":
        # Extract repo from URL if needed (handles both "owner/repo" and "https://github.com/owner/repo/...")
        repo = extract_repo_from_url(source_repo)
        if not repo or "/" not in repo or len(repo.split("/")) != 2:
            return RedirectResponse(url="/settings?error=Invalid+repo+format.+Use+owner/repo", status_code=302)
        # Check if repo already exists
        if any(s.get("repo") == repo for s in sources):
            return RedirectResponse(url="/settings?error=Repository+already+exists", status_code=302)
    else:
        return RedirectResponse(url="/settings?error=Invalid+source+type", status_code=302)
    
    new_source = {
        "name": source_name,
        "type": source_type,
        "enabled": True,
        "is_default": False
    }
    
    if source_type == "mirror":
        new_source["url"] = source_url
    elif source_type == "github":
        new_source["repo"] = repo
    
    sources.append(new_source)
    config["pogo_sources"] = sources
    save_config(config)
    
    # Clear cache to fetch from new source
    get_available_versions.cache_clear()
    
    log(f"Added PoGO source: {source_name} ({source_type})", None, "CONFIG")
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/settings/delete-pogo-source", response_class=HTMLResponse)
def delete_pogo_source(request: Request, source_name: str = Form(...)):
    """Delete a PoGO source"""
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    sources = config.get("pogo_sources", [])
    
    # Find and remove the source by name
    sources = [s for s in sources if s.get("name") != source_name]
    config["pogo_sources"] = sources
    save_config(config)
    
    # Clear cache
    get_available_versions.cache_clear()
    
    log(f"Deleted PoGO source: {source_name}", None, "CONFIG")
    return RedirectResponse(url="/settings", status_code=302)

@app.post("/settings/toggle-pogo-source", response_class=HTMLResponse)
def toggle_pogo_source(request: Request, source_name: str = Form(...), enabled: str = Form(...)):
    """Toggle a PoGO source enabled/disabled"""
    if redirect := require_login(request):
        return redirect
    
    config = load_config()
    sources = config.get("pogo_sources", [])
    
    for source in sources:
        if source.get("name") == source_name:
            source["enabled"] = enabled == "true"
            break
    
    config["pogo_sources"] = sources
    save_config(config)
    
    # Clear cache
    get_available_versions.cache_clear()
    
    log(f"Toggled PoGO source {source_name}: {enabled}", None, "CONFIG")
    return RedirectResponse(url="/settings", status_code=302)

@app.get("/update-status")
def get_update_status():
    return {
        "status": update_in_progress,
        "progress": current_progress,
        "message": "Installation in progress..." if update_in_progress else "Idle"
    }

@app.get("/api/status")
async def api_status(request: Request, apk_type: str = "google"):
    if not is_logged_in(request):
        return {"error": "Not authenticated"}
    
    # Validate apk_type parameter
    if apk_type not in ("google", "samsung"):
        apk_type = "google"
    
    log(f"API /status requested with apk_type={apk_type}", None, "DEBUG")
    status_data = await get_status_data_with_tailwind_classes(apk_type)
    return status_data

@app.get("/api/pogo-versions")
async def api_pogo_versions(request: Request):
    """Returns ALL available PoGO versions (Google and Samsung) for dropdown"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}

    google_versions = get_available_local_google_versions()
    samsung_versions = get_available_samsung_versions()

    # Combine and sort all versions
    all_versions = []
    all_versions.extend(google_versions)
    all_versions.extend(samsung_versions)

    sorted_versions = sorted(
        all_versions,
        key=lambda x: [int(n) for n in x["version"].split(".")],
        reverse=True
    )

    return {
        "versions": sorted_versions,
        "latest": get_available_local_versions("all").get("latest", {}),
        "previous": get_available_local_versions("all").get("previous", {})
    }


@app.get("/api/mitm-versions")
async def api_mitm_versions(request: Request):
    """Returns available MITM (MapWorld) versions for dropdown"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}

    mitm_versions = get_available_mitm_versions()

    return {
        "versions": mitm_versions
    }

@app.get("/api/pif-versions")
async def api_pif_versions(request: Request):
    """Endpoint to get available PIF versions"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}
        
    versions = await get_pif_versions_for_ui()
    return {"versions": versions}

@app.get("/api/all-module-versions")
async def api_all_module_versions(request: Request):
    """Returns combined module versions for UI"""
    if not is_logged_in(request):
        return {"error": "Not authenticated"}
        
    versions = await get_all_module_versions_for_ui()
    return versions

@app.post("/devices/restart-apps", response_class=HTMLResponse)
async def restart_apps(request: Request, device_ip: str = Form(...)):
    if redirect := require_login(request):
        return redirect
    
    try:
        device_id = format_device_id(device_ip)
        
        device_details = get_device_details(device_id)
        display_name = device_details.get("display_name", device_id.split(":")[0] if ":" in device_id else device_id)
        
        config = load_config()
        device = next((d for d in config["devices"] if d["ip"] == device_id), None)
        control_enabled = device and device.get("control_enabled", False)
        
        log("Restarting apps", device_id, "MONITOR")
        success = await optimized_app_start(device_id, control_enabled)

        if success:
            await notify_apps_restarted(display_name, device_id, "manual restart from web UI")
            asyncio.create_task(watch_back_online(device_id, display_name))
        else:
            await notify_apps_restart_failed(display_name, device_id, "manual restart from web UI")

        if success:
            return RedirectResponse(url="/status?success=Apps restarted successfully", status_code=302)
        else:
            return RedirectResponse(url="/status?error=Failed to restart apps", status_code=302)
    except Exception as e:
        log(f"Error restarting apps: {str(e)}", device_id, "ERROR")
        return RedirectResponse(url="/status?error=Failed to restart apps", status_code=302)

@app.post("/devices/reboot", response_class=HTMLResponse)
async def reboot_device(request: Request, device_ip: str = Form(...)):
    if redirect := require_login(request):
        return redirect

    device_id = format_device_id(device_ip)
    try:
        device_details = get_device_details(device_id)
        display_name = device_details.get("display_name", device_id.split(":")[0] if ":" in device_id else device_id)

        log("Rebooting device", device_id, "MONITOR")

        await asyncio.get_event_loop().run_in_executor(
            None, adb_pool.execute_command, device_id, ["adb", "reboot"]
        )
        await notify_device_reboot(display_name, device_id, "manual reboot from web UI")

        return RedirectResponse(url="/status?success=Reboot command sent", status_code=302)
    except Exception as e:
        log(f"Error rebooting device: {str(e)}", device_id, "ERROR")
        return RedirectResponse(url="/status?error=Failed to reboot device", status_code=302)

@app.websocket("/ws/htmx/status")
async def websocket_htmx_endpoint(websocket: WebSocket):
    """WebSocket endpoint for HTMX streaming updates"""
    await ws_manager.connect(websocket)
    try:
        status_data = await get_status_data()
        html = templates.env.get_template("partials/device_table.html").render(
            devices=status_data["devices"]
        )
        await websocket.send_text(html)

        while True:
            try:
                data = await websocket.receive_text()

                if data == "refresh":
                    status_data = await get_status_data()
                    html = templates.env.get_template("partials/device_table.html").render(
                        devices=status_data["devices"]
                    )
                    await websocket.send_text(html)
            except asyncio.TimeoutError:
                await asyncio.sleep(1)
    except WebSocketDisconnect:
        ws_manager.disconnect(websocket)

@app.get("/api/update-progress", response_class=HTMLResponse)
def get_update_progress():
    """Returns the current update progress as HTML for HTMX"""
    progress_html = f"""
    <div class="bg-dark-800 rounded-lg p-4 border border-gray-700">
        <div class="overflow-hidden h-2 mb-4 text-xs flex rounded bg-gray-700">
            <div class="w-{current_progress}% shadow-none flex flex-col text-center whitespace-nowrap text-white justify-center bg-blue-500 transition-all duration-500"></div>
        </div>
        <p class="text-center text-sm text-gray-300">
            {current_progress}% Complete
        </p>
    </div>
    """
    return HTMLResponse(content=progress_html)

if __name__ == "__main__":
    import uvicorn
    uvicorn.run(app, host="0.0.0.0", port=8000)
