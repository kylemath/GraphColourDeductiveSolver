#!/usr/bin/env python3
"""2-Column ANSI Studio Dashboard (2/3 Compute & Traffic | 1/3 IoT, Nest & Network)."""
import concurrent.futures
import json
import math
import os
import re
import shutil
import socket
import ssl
import subprocess
import sys
import threading
import time
import urllib.request

RST = "\033[0m"
BOLD = "\033[1m"
DIM = "\033[2m"
CYAN = "\033[38;5;51m"
BLUE = "\033[38;5;39m"
GREEN = "\033[38;5;46m"
YELLOW = "\033[38;5;226m"
RED = "\033[38;5;196m"
MAGENTA = "\033[38;5;201m"
GRAY = "\033[38;5;244m"

OUI_MAP = {
    "7c:2e:bd": "Google/Nest", "1c:f2:9a": "Google/Nest", "30:fd:38": "Google/Nest",
    "f4:f5:d8": "Google/Nest", "54:60:09": "Google/Nest", "d8:6c:63": "Google/Nest",
    "48:d6:d5": "Google/Nest", "a4:77:33": "Google/Nest", "f8:8f:ca": "Google/Nest",
    "38:8b:59": "Google/Nest", "d8:8c:79": "Google/Nest", "20:df:b9": "Google/Nest",
    "b0:2a:43": "Nest-Hub", "18:b4:30": "Nest-Device",
    "9c:1e:95": "ISP-Router",
    "50:c7:bf": "TP-Link/Kasa", "b0:be:76": "TP-Link/Tapo", "60:32:b1": "TP-Link/Kasa",
    "98:da:c4": "TP-Link", "1c:3b:f3": "TP-Link", "ac:84:c6": "TP-Link",
    "68:ff:7b": "TP-Link", "c0:06:c3": "TP-Link", "e4:fa:c4": "TP-Link",
    "d8:07:b6": "TP-Link", "3c:52:a1": "TP-Link",
    "24:0a:c4": "ESP/SmartPlug", "30:ae:a4": "ESP/SmartPlug", "84:cc:a8": "ESP/SmartPlug",
    "ec:fa:bc": "ESP/SmartPlug", "dc:4f:22": "ESP/SmartPlug", "a4:cf:12": "ESP/SmartPlug",
    "48:3f:da": "ESP/SmartPlug", "c8:c9:a3": "ESP/SmartPlug", "94:b9:7e": "ESP/SmartPlug",
    "7c:9e:bd": "ESP/SmartPlug", "e8:db:84": "ESP/SmartPlug", "40:f5:20": "ESP/SmartPlug",
    "bc:dd:c2": "ESP/SmartPlug", "5c:cf:7f": "ESP/SmartPlug", "18:fe:34": "ESP/SmartPlug",
    "60:01:94": "ESP/SmartPlug",
    "d8:f1:5b": "Tuya/Smart", "70:89:76": "Tuya/Smart", "10:d5:61": "Tuya/Smart",
    "68:57:2d": "Tuya/Smart", "18:69:d8": "Tuya/Smart", "50:8a:06": "Tuya/Smart",
    "ec:1a:59": "Belkin/Wemo", "94:10:3e": "Belkin/Wemo", "b4:75:0e": "Belkin/Wemo",
    "14:91:82": "Belkin/Wemo", "c4:41:1e": "Belkin/Wemo",
    "00:17:88": "Philips-Hue", "ec:b5:fa": "Philips-Hue",
    "00:0f:ef": "Lutron", "bc:ae:c5": "Lutron",
    "48:e1:e9": "Meross", "34:ea:34": "Meross",
    "2c:aa:8e": "Wyze", "7c:78:b2": "Wyze", "d0:3f:27": "Wyze",
    "f0:f0:a4": "Amazon/Echo", "74:c2:46": "Amazon/Echo", "fc:65:de": "Amazon/Echo",
    "44:65:0d": "Amazon/Echo", "68:54:fd": "Amazon/Echo", "a0:02:dc": "Amazon/Echo",
    "00:0e:58": "Sonos", "5c:aa:fd": "Sonos", "78:28:ca": "Sonos", "94:9f:3e": "Sonos",
    "b8:e9:37": "Sonos", "34:7e:5c": "Sonos",
    "a4:83:e7": "Apple", "f0:18:98": "Apple", "3c:22:fb": "Apple", "dc:a9:04": "Apple",
}
IOT_LABELS = {
    "_airplay": "AirPlay / Apple TV",
    "_raop": "AirPlay Audio",
    "_asquic": "Apple QUIC / AirPlay",
    "_companion-link": "Apple Continuity",
    "_androidtvremote2": "Google / Android TV",
    "_googlecast": "Chromecast / Nest",
    "_googlezone": "Nest Speaker Group",
    "_googlerpc": "Google Nest RPC",
    "_hap": "HomeKit Accessory",
    "_homekit": "Apple HomeKit",
    "_matter": "Matter Device",
    "_matterc": "Matter Setup",
    "_meshcop": "Thread Border Router",
    "_spotify-connect": "Spotify Connect",
    "_sonos": "Sonos Speaker",
    "_ipp": "Network Printer",
    "_ipps": "Secure Printer",
    "_smb": "SMB File Share",
    "_ssh": "SSH Server",
    "_rfb": "Screen Share / VNC",
    "_sleep-proxy": "Bonjour Sleep Proxy",
    "_rdlink": "Apple Device Link",
    "_esphomelib": "ESPHome IoT",
    "_amzn-wplay": "Amazon Fire/Echo",
}
_WB_CACHE = {
    "ts": 0.0, "loading": False, "wifi": {}, "bt": {}, "iot": set(),
    "lan_meta": {}, "ip_bytes": {}, "mdns_bytes": [0, 0], "dev_flows": {}, "web_sites": {}, "rdns": {},
}


def fmt_b(b):
    if b >= 1024**3:
        return f"{b/(1024**3):.1f}G"
    if b >= 1024**2:
        return f"{b/(1024**2):.1f}M"
    if b >= 1024:
        return f"{b/1024:.0f}K"
    return f"{int(b)}B"


def classify_endpoint(ep):
    ep = ep.strip()
    if ep.startswith("fe80::"):
        iface = ep.split("%")[1].split(".")[0] if "%" in ep else "link"
        return f"AppleLink({iface})"
    if ":" in ep and ep.count(":") >= 2 and "." in ep.rsplit(":", 1)[-1]:
        ip, port = ep.rsplit(".", 1)
    elif ":" in ep:
        ip, port = ep.rsplit(":", 1)
    else:
        ip, port = ep, ""
    if ip in ("100.78.248.42",):
        return f"Fulk-MBP:{port}"
    if ip in ("100.69.41.79",):
        return f"Pixel-10a:{port}"
    if ip in ("100.87.6.73",):
        return f"Claire-MB:{port}"
    if ip.startswith(("17.", "2620:149:")):
        return f"Apple-Push:{port}"
    if ip.startswith(("2607:f8b0:", "2001:4860:", "74.125.", "142.250.", "172.217.", "216.58.", "8.8.")):
        return f"Google:{port}"
    if ip.startswith(("2606:4700:", "1.1.1.", "104.16.", "104.18.", "172.64.")):
        return f"Cloudflare:{port}"
    if ip.startswith(("140.82.", "185.199.")):
        return f"GitHub:{port}"
    if ip.startswith(("2600:9000:", "52.", "54.", "3.", "18.")):
        return f"AWS:{port}"
    if ip.startswith("192.168."):
        meta = _WB_CACHE["lan_meta"].get(ip)
        lbl = meta["label"].split()[0] if meta else ip.rsplit(".", 1)[-1]
        return f"{lbl}(.{ip.rsplit('.',1)[-1]}):{port}"
    return f"{ip[:14]}:{port}"


def classify_web_service(ep, proc_name=""):
    ep = ep.strip()
    if ep.startswith("127.0.0.1"):
        return "Chrome DevTools" if ":9222" in ep else "Localhost IPC"
    if ep.startswith("fe80::"):
        return "Apple Continuity / AirDrop"
    if ":" in ep and ep.count(":") >= 2 and "." in ep.rsplit(":", 1)[-1]:
        ip, port = ep.rsplit(".", 1)
    elif ":" in ep:
        ip, port = ep.rsplit(":", 1)
    else:
        ip, port = ep, ""
    if ip == "100.78.248.42":
        return "Tailscale ↔ Fulk's MBP"
    if ip == "100.69.41.79":
        return "Tailscale ↔ Pixel 10a"
    if ip == "100.87.6.73":
        return "Tailscale ↔ Claire's MB"
    if ip.startswith(("17.", "2620:149:")):
        return "Apple iCloud / APNs Push"
    if port == "3478" or ip.startswith("74.125.") or "4864:4:" in ip:
        return "Google Meet / WebRTC STUN"
    if ip.startswith("2607:f8b0:") or ip.startswith(("142.250.", "172.217.")):
        return "YouTube / Google Video" if ("Chrome" in proc_name or "Safari" in proc_name or port == "443") else "Google Cloud / Gemini API"
    if ip.startswith("2001:4860:"):
        return "Google Cloud / Workspace"
    if ip.startswith(("2606:4700:", "104.16.", "104.18.", "172.64.", "1.1.1.")):
        return "Cloudflare Web / CDN"
    if ip.startswith(("140.82.", "185.199.")):
        return "GitHub"
    if ip.startswith(("2600:9000:", "52.", "54.", "3.", "18.")):
        return "Amazon AWS / CloudFront"
    if ip.startswith(("2a03:2880:", "157.240.")):
        return "Meta / Instagram / FB"
    if ip.startswith("192.168."):
        meta = _WB_CACHE["lan_meta"].get(ip)
        lbl = meta["label"].split()[0] if meta else ip
        return f"LAN ↔ {lbl} (.{ip.rsplit('.',1)[-1]})"
    return f"Web ({ip[:15]}:{port})"


def format_iot_svc(svc):
    if svc.startswith("("):
        return svc, ""
    key = svc.split(".")[0]
    if key in IOT_LABELS:
        return key, IOT_LABELS[key]
    if re.fullmatch(r"_[0-9A-Fa-f]{12}", key):
        return key, "Device/Matter ID"
    return key, "mDNS Service"


def run_cmd(cmd, timeout=3):
    try:
        return subprocess.run(cmd, capture_output=True, text=True, timeout=timeout).stdout.strip()
    except Exception:
        return ""


def vis_len(text):
    plain = re.sub(r"\033\[[0-9;]*m", "", text)
    return sum(0 if ord(ch) == 0xFE0F else (2 if ord(ch) >= 0x1F300 or ch in "⚡📶🔵" else 1) for ch in plain)


def pad_vis(text, width):
    vl = vis_len(text)
    if vl > width:
        # Trim plain characters safely
        plain = re.sub(r"\033\[[0-9;]*m", "", text)
        return plain[: max(0, width - 1)] + "…"
    return text + (" " * (width - vl))


def meter(pct, width=12, color=GREEN):
    pct = max(0.0, min(100.0, pct))
    filled = int(round((pct / 100.0) * width))
    c = RED if pct > 85 else (YELLOW if pct > 60 else color)
    return f"{c}[{'█' * filled}{'░' * (width - filled)}]{RST} {pct:4.0f}%"


def get_machine_stats():
    ncpu = int(run_cmd(["sysctl", "-n", "hw.ncpu"]) or 1)
    mem_gb = int(run_cmd(["sysctl", "-n", "hw.memsize"]) or 1) / (1024**3)
    top_out = run_cmd(["top", "-l", "1", "-n", "0"])
    cpu_used = 0.0
    m_cpu = re.search(r"CPU usage:\s+([\d.]+)% user,\s+([\d.]+)% sys", top_out)
    if m_cpu:
        cpu_used = float(m_cpu.group(1)) + float(m_cpu.group(2))
    mem_used_gb = 0.0
    m_mem = re.search(r"PhysMem:\s+(\d+)([MG])\s+used", top_out)
    if m_mem:
        val = float(m_mem.group(1))
        mem_used_gb = val if m_mem.group(2) == "G" else val / 1024.0
    mem_pct = (mem_used_gb / mem_gb) * 100.0 if mem_gb > 0 else 0.0
    gpu_out = run_cmd(["bash", "-c", "ioreg -r -d 1 -c IOAccelerator 2>/dev/null | awk -F'Device Utilization %\"=' 'NF>1{split($2,a,\",\"); print a[1]; exit}'"])
    gpu_pct = float(gpu_out) if gpu_out.strip().isdigit() else 0.0
    disk_mbs = run_cmd(["bash", "-c", "iostat -d -c 2 disk0 2>/dev/null | tail -n 1 | awk '{print $3}'"]) or "0.0"
    therm = run_cmd(["bash", "-c", "pmset -g therm 2>/dev/null | awk -F'= ' '/CPU_Speed_Limit/{print $2\"%\"; exit}'"]) or "100%"
    return ncpu, cpu_used, mem_used_gb, mem_gb, mem_pct, gpu_pct, disk_mbs, therm


def get_ps_rows():
    out = run_cmd(["bash", "-c", "ps -eo pid,pcpu,pmem,rss,etime,args -r | awk 'NR>1' | head -n 18"])
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 5)
        if len(parts) >= 6 and "dash.py" not in parts[5] and "ps -eo" not in parts[5]:
            rows.append((parts[0], float(parts[1]), float(parts[2]), int(parts[3]) / (1024 * 1024), parts[4], parts[5]))
    return rows


def get_gpu_pids():
    out = run_cmd(["bash", "-c", "ioreg -l -r -c IOAccelerator 2>/dev/null | awk -F'pid ' '/IOUserClientCreator/{split($2,a,\",\"); print a[1]}' | sort -u"])
    return set(out.splitlines())


def parse_proc_label(args):
    toks = args.split()
    exe = os.path.basename(toks[0]) if toks else ""
    if "Antigravity" in args:
        return "Antigravity", " ".join(toks[1:]) or exe
    if ".nvm" in args or exe == "node":
        script = next((t for t in toks[1:] if not t.startswith("-")), exe)
        return "Node/MCP", os.path.basename(script)
    if "python" in exe.lower():
        script_tok = next((t for t in toks[1:] if not t.startswith("-") and (t.endswith(".py") or "/" in t)), "")
        if script_tok:
            parts = [p for p in script_tok.split("/") if p]
            home_idx = parts.index("Users") + 2 if "Users" in parts and len(parts) > parts.index("Users") + 2 else 0
            proj = parts[home_idx] if home_idx < len(parts) else "python"
            return proj[:16], os.path.basename(script_tok) + (" " + " ".join(toks[toks.index(script_tok)+1:]) if script_tok in toks else "")
        return "python", " ".join(toks[1:])
    if exe == "Google":
        return "Chrome", " ".join(toks[1:]) or "Chrome"
    return exe[:16], " ".join(toks[1:]) or exe


def norm_etime(et):
    if "-" in et:
        d, rest = et.split("-", 1)
        return f"{int(d):02d}-{rest:>8s}"
    if et.count(":") == 1:
        return f"00-00:{et:>5s}"
    return f"00-{et:>8s}"


def find_bandit_summary(cwd):
    for p in [
        os.path.join(cwd, "bandit_summary.json"),
        "/Users/kylemathewson/4ct_studio/campaign/bandit_summary.json",
        "/Users/fulkanjou/GCOct26/overnight_campaign/bandit_summary.json",
    ]:
        if os.path.exists(p):
            try:
                return p, json.load(open(p))
            except Exception:
                pass
    return None, None


def get_if_and_app_net():
    net_out = run_cmd(["bash", "-c", "netstat -ibn | awk '/en0 |en1 |utun/ && $7~/^[0-9]+$/ {print $1, $5, $7, $8, $10}'"])
    if_stats, seen_if = [], set()
    for line in net_out.splitlines():
        p = line.split()
        if len(p) == 5 and p[0] not in seen_if:
            seen_if.add(p[0])
            ipkts, ibytes, opkts, obytes = int(p[1]), int(p[2]), int(p[3]), int(p[4])
            if p[0].startswith("utun") and ipkts == 0 and opkts == 0:
                continue
            if_stats.append((p[0], ipkts, ibytes, opkts, obytes))
    nt_out = run_cmd(["bash", "-c", "nettop -P -L 1 -n -J bytes_in,bytes_out 2>/dev/null | awk -F',' 'NR>1 && ($2+0>0 || $3+0>0) {print $1, $2, $3}'"])
    procs = []
    for line in nt_out.splitlines():
        p = line.split()
        if len(p) == 3:
            name, bin_b, bout_b = p[0].rsplit(".", 1)[0], int(p[1]), int(p[2])
            procs.append((bin_b + bout_b, name, bin_b, bout_b))
    procs.sort(reverse=True)
    return if_stats, procs[:6]


def get_listening_ports():
    out = run_cmd(["bash", "-c", "lsof -iTCP -sTCP:LISTEN -nP 2>/dev/null | awk 'NR>1 {print $2, $9}' | sort -u"])
    seen, servers = set(), []
    for line in out.splitlines():
        parts = line.split()
        if len(parts) < 2:
            continue
        pid, port = parts[0], parts[1].rsplit(":", 1)[-1]
        if (pid, port) in seen:
            continue
        seen.add((pid, port))
        args = run_cmd(["ps", "-p", pid, "-o", "args="])
        proj, task = parse_proc_label(args) if args else ("?", "")
        servers.append((port, pid, proj, task))
    servers.sort(key=lambda x: int(x[0]) if x[0].isdigit() else 99999)
    return servers[:6]


def get_lan_and_ts():
    ts_out = []
    try:
        tj = json.loads(run_cmd(["tailscale", "status", "--json"], timeout=2) or "{}")
        sf = tj.get("Self") or {}
        if sf.get("TailscaleIPs"):
            ts_out.append(f"{sf['TailscaleIPs'][0]:13s} {sf.get('HostName','self')[:11]:11s} local")
        for p in (tj.get("Peer") or {}).values():
            pip = (p.get("TailscaleIPs") or ["?"])[0]
            pnm = (p.get("HostName") or "?").replace("’", "'")[:11]
            rx, tx = p.get("RxBytes") or 0, p.get("TxBytes") or 0
            ts_out.append(f"{pip:13s} {pnm:11s} ↓{fmt_b(rx)} ↑{fmt_b(tx)}")
    except Exception:
        ts_out = run_cmd(["bash", "-c", "tailscale status 2>/dev/null | head -n 5"]).splitlines()
    arp_out = run_cmd(["bash", "-c", "arp -a 2>/dev/null | grep -v incomplete | grep -v '224.0.0\\|239.255\\|255.255'"]).splitlines()
    nest_devs, lan_devs = [], []
    for line in arp_out:
        m = re.search(r"\(([\d.]+)\)\s+at\s+([0-9a-f:]+)\s+on\s+(\S+)", line)
        if not m:
            continue
        ip, mac, iface = m.group(1), m.group(2), m.group(3)
        oui = ":".join(f"{int(x,16):02x}" for x in mac.split(":")[:3]) if ":" in mac else ""
        meta = _WB_CACHE["lan_meta"].get(ip)
        vendor = OUI_MAP.get(oui, "")
        if meta:
            role, cat = meta["label"], meta["cat"]
        else:
            is_priv = ":" in mac and (int(mac.split(":")[0], 16) & 2) != 0
            if ip == "192.168.86.1":
                role, cat = "Nest-Router", "nest"
            elif ip in ("192.168.1.65", "192.168.86.20"):
                role, cat = f"Mac-Studio({iface})", "comp"
            elif "Google" in vendor or "Nest" in vendor:
                role, cat = ("Nest-WAN" if ip.startswith("192.168.1.") else vendor), "nest"
            elif is_priv or vendor == "Apple":
                role, cat = (vendor or "Phone/PrivMAC"), "comp"
            else:
                role, cat = ("ISP-Router" if ip.endswith(".254") else (vendor or f"IoT/{oui}")), "smart"
        rx_b, tx_b = _WB_CACHE["ip_bytes"].get(ip, [0, 0])
        if rx_b > 0 or tx_b > 0:
            role = f"{role} ↓{fmt_b(rx_b)} ↑{fmt_b(tx_b)}"
        if cat == "nest":
            nest_devs.append((ip, role, mac))
        else:
            lan_devs.append((ip, iface, role, cat))
    return ts_out, nest_devs, lan_devs


def _probe_lan_device(ip_mac):
    ip, mac = ip_mac
    oui = ":".join(f"{int(x,16):02x}" for x in mac.split(":")[:3]) if ":" in mac else ""
    vendor = OUI_MAP.get(oui, "")
    ports = []
    rx_add, tx_add = 0, 0
    for p in (22, 80, 443, 7000, 8008, 8443, 9999, 6668, 62078):
        s = socket.socket()
        s.settimeout(0.16)
        tx_add += 60
        if s.connect_ex((ip, p)) == 0:
            ports.append(p)
            rx_add += 60
        s.close()
    rtt, rtt_ms = "", None
    tx_add += 84
    pout = run_cmd(["ping", "-c", "1", "-W", "400", ip], timeout=1)
    mr = re.search(r"time=([\d.]+)\s*ms", pout)
    if mr:
        rtt_ms = float(mr.group(1))
        rtt = f"{rtt_ms:.0f}ms"
        rx_add += 84
    name, bssid, rssi = "", "", None
    if 8443 in ports or 8008 in ports:
        try:
            ctx = ssl._create_unverified_context()
            req = urllib.request.urlopen(f"https://{ip}:8443/setup/eureka_info", timeout=1.5, context=ctx)
            raw = req.read()
            tx_add += 180
            rx_add += len(raw)
            info = json.loads(raw.decode())
            name = (info.get("name") or "").strip()
            bssid = (info.get("bssid") or "").strip().lower()
            rssi = info.get("signal_level")
        except Exception:
            pass
    prev_b = _WB_CACHE["ip_bytes"].get(ip, [0, 0])
    _WB_CACHE["ip_bytes"][ip] = [prev_b[0] + rx_add, prev_b[1] + tx_add]
    is_priv = ":" in mac and (int(mac.split(":")[0], 16) & 2) != 0
    is_nest = bool(name) or ("Google" in vendor or "Nest" in vendor) or ip == "192.168.86.1"
    if name:
        hub_tag = f"@{bssid[-5:]}" if bssid else ""
        sig_tag = f" {rssi}dB" if rssi is not None else (f" {rtt}" if rtt else "")
        return ip, {"label": f"{name[:12]}{hub_tag}{sig_tag}", "cat": "nest", "rtt_ms": rtt_ms, "bssid": bssid, "rssi": rssi, "mac": mac}
    if is_nest:
        base = "Nest-Router" if ip == "192.168.86.1" else ("Nest-WAN" if ip.startswith("192.168.1.") else (vendor or "Google/Nest"))
        return ip, {"label": f"{base} {rtt}".strip(), "cat": "nest", "rtt_ms": rtt_ms, "bssid": "", "rssi": None, "mac": mac}
    if ip in ("192.168.1.65", "192.168.86.20"):
        base, cat = ("Mac-en0" if ip.endswith(".65") else "Mac-en1"), "comp"
    elif 62078 in ports:
        base, cat = "iPhone/iPad", "comp"
    elif 9999 in ports:
        base, cat = "Kasa-Plug", "smart"
    elif 6668 in ports:
        base, cat = "Tuya-Plug", "smart"
    elif 7000 in ports:
        base, cat = "AirPlay", "comp"
    elif 22 in ports:
        base, cat = "SSH-Host", "comp"
    elif vendor == "Apple":
        base, cat = "Apple-Dev", "comp"
    elif vendor:
        base, cat = vendor, "smart"
    elif is_priv:
        base, cat = "Phone/PrivMAC", "comp"
    elif ip.endswith(".254"):
        base, cat = "ISP-Router", "smart"
    else:
        base, cat = f"IoT/{oui}" + (":Web" if (80 in ports or 443 in ports) else ""), "smart"
    return ip, {"label": f"{base} {rtt}".strip(), "cat": cat, "rtt_ms": rtt_ms, "bssid": "", "rssi": None, "mac": mac}


def _refresh_wb_cache():
    try:
        try:
            subprocess.run(
                ["bash", "-c", "for net in 192.168.86 192.168.1; do for i in {1..254}; do ping -c1 -W1 $net.$i >/dev/null 2>&1 & done; done; wait"],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=4,
            )
        except Exception:
            pass
        try:
            nt_sock = run_cmd(["bash", "-c", "nettop -L 1 -n -J bytes_in,bytes_out 2>/dev/null"], timeout=3)
            mdns_rx, mdns_tx = 0, 0
            sock_map = {}
            cur_proc = "system"
            dflows = _WB_CACHE["dev_flows"]
            wsites = _WB_CACHE["web_sites"]
            for box in dflows.values():
                for fk in box:
                    box[fk][2] = False
            for box in wsites.values():
                for fk in box:
                    box[fk][2] = False
            studio_web = {}
            for line in nt_sock.splitlines():
                p = line.split(",")
                if len(p) < 3:
                    continue
                col0 = p[0].strip()
                if "<->" not in col0 and "." in col0 and not col0.startswith(("tcp", "udp")):
                    cur_proc = col0.rsplit(".", 1)[0][:12]
                    continue
                if not (p[1].isdigit() or p[2].isdigit()):
                    continue
                bi, bo = int(p[1] or 0), int(p[2] or 0)
                if bi == 0 and bo == 0:
                    continue
                if ":5353" in col0 or ".5353" in col0:
                    mdns_rx += bi
                    mdns_tx += bo
                for ip_m in re.findall(r"(192\.168\.\d+\.\d+)", col0):
                    cur = sock_map.get(ip_m, [0, 0])
                    sock_map[ip_m] = [cur[0] + bi, cur[1] + bo]
                if "<->" in col0:
                    lhs, rhs = col0.split("<->", 1)
                    if "*:*" in rhs or "*.*" in rhs:
                        continue
                    dst_lbl = classify_endpoint(rhs)
                    sbox = dflows.setdefault("🖥 Mac Studio (Local)", {})
                    f_key = f"{cur_proc}→{dst_lbl}"
                    prev_f = sbox.get(f_key, [0, 0, True])
                    sbox[f_key] = [max(prev_f[0], bi), max(prev_f[1], bo), True]

                    w_svc = classify_web_service(rhs, cur_proc)
                    cur_sw = studio_web.get(w_svc, [0, 0])
                    studio_web[w_svc] = [cur_sw[0] + bi, cur_sw[1] + bo]

                    if "Fulk-MBP" in dst_lbl or "100.78.248.42" in lhs:
                        fbox = dflows.setdefault("💻 Fulk's MacBook Pro", {})
                        rk = f"MBP↔Studio({cur_proc})"
                        pf = fbox.get(rk, [0, 0, True])
                        fbox[rk] = [max(pf[0], bo), max(pf[1], bi), True]
                        w_mbp = wsites.setdefault("💻 Fulk's MacBook Pro", {})
                        pm = w_mbp.get(f"Tailscale ({cur_proc})", [0, 0, True])
                        w_mbp[f"Tailscale ({cur_proc})"] = [max(pm[0], bo), max(pm[1], bi), True]
                    elif dst_lbl.startswith("AppleLink"):
                        abox = dflows.setdefault("📱 iPhone / Continuity", {})
                        rk = f"{cur_proc}↔{dst_lbl}"
                        pf = abox.get(rk, [0, 0, True])
                        abox[rk] = [max(pf[0], bi), max(pf[1], bo), True]
                        w_iph = wsites.setdefault("📱 iPhone & Continuity", {})
                        pi = w_iph.get(f"Apple Handoff ({cur_proc})", [0, 0, True])
                        w_iph[f"Apple Handoff ({cur_proc})"] = [max(pi[0], bi), max(pi[1], bo), True]
            w_st_box = wsites.setdefault("🖥 Kyle's Mac Studio", {})
            for w_svc, (wb_i, wb_o) in studio_web.items():
                pw = w_st_box.get(w_svc, [0, 0, True])
                w_st_box[w_svc] = [max(pw[0], wb_i), max(pw[1], wb_o), True]
            if mdns_rx or mdns_tx:
                _WB_CACHE["mdns_bytes"] = [mdns_rx, mdns_tx]
                ib = dflows.setdefault("🏠 IoT / mDNS Multicast", {})
                ib["*:5353↔LAN"] = [mdns_rx, mdns_tx, True]
            for ip_m, (bi, bo) in sock_map.items():
                prev = _WB_CACHE["ip_bytes"].get(ip_m, [0, 0])
                _WB_CACHE["ip_bytes"][ip_m] = [max(prev[0], bi), max(prev[1], bo)]
        except Exception:
            pass
        try:
            p_gc = subprocess.Popen(["dns-sd", "-Z", "_googlecast._tcp", "local."], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            time.sleep(1.0)
            p_gc.terminate()
            gc_out, _ = p_gc.communicate(timeout=2)
            w_tv = _WB_CACHE["web_sites"].setdefault("📺 TVs & Nest Media", {})
            for ln in gc_out.splitlines():
                if "TXT" in ln and "fn=" in ln:
                    fn_m = re.search(r'"fn=([^"]+)"', ln)
                    md_m = re.search(r'"md=([^"]+)"', ln)
                    rs_m = re.search(r'"rs=([^"]*)"', ln)
                    if fn_m:
                        fn_s = fn_m.group(1)[:12]
                        md_s = (md_m.group(1) if md_m else "Cast").replace("Google ", "")[:10]
                        app_s = (rs_m.group(1).strip() if (rs_m and rs_m.group(1).strip()) else "Idle/Backdrop")[:12]
                        w_tv[f"{fn_s}→{app_s}"] = [180, 180, True]
        except Exception:
            pass
        try:
            arp_out = run_cmd(["bash", "-c", "arp -a 2>/dev/null | grep -v incomplete | grep -v '224.0.0\\|239.255\\|255.255'"]).splitlines()
            targets = []
            for line in arp_out:
                m = re.search(r"\(([\d.]+)\)\s+at\s+([0-9a-f:]+)\s+on\s+", line)
                if m:
                    targets.append((m.group(1), m.group(2)))
            with concurrent.futures.ThreadPoolExecutor(max_workers=20) as ex:
                for ip, meta in ex.map(_probe_lan_device, targets):
                    _WB_CACHE["lan_meta"][ip] = meta
                    rx_b, tx_b = _WB_CACHE["ip_bytes"].get(ip, [0, 0])
                    if ip in ("192.168.1.65", "192.168.86.20"):
                        continue
                    cat = meta.get("cat")
                    lbl = meta.get("label", ip).split()[0]
                    bname = "🔊 Google Nest Flows" if cat == "nest" else ("📱 Phones & PCs (LAN)" if cat == "comp" else "🔌 Smart Device Flows")
                    bx = _WB_CACHE["dev_flows"].setdefault(bname, {})
                    dst_h = f"@{meta['bssid'][-5:]}" if meta.get("bssid") else "↔Studio/GW"
                    bx[f".{ip.rsplit('.',1)[-1]}({lbl[:9]}){dst_h}"] = [rx_b, tx_b, True]
        except Exception:
            pass
        cur_wifi = {}
        try:
            ap = json.loads(run_cmd(["system_profiler", "SPAirPortDataType", "-json"], timeout=12) or "{}")
            for iface in ap.get("SPAirPortDataType", [{}])[0].get("spairport_airport_interfaces", []):
                cur = iface.get("spairport_current_network_information")
                if isinstance(cur, dict) and cur.get("_name"):
                    ch = str(cur.get("spairport_network_channel", "?")).split("(")[0].strip()
                    sig = cur.get("spairport_signal_noise") or cur.get("spairport_security_mode", "").replace("spairport_security_mode_", "").replace("_personal", "").upper()
                    cur_wifi[cur["_name"]] = (ch, sig or "CONN", True)
                for net in iface.get("spairport_airport_other_local_wireless_networks", []):
                    ssid = net.get("_name", "?")
                    if ssid not in cur_wifi:
                        ch = str(net.get("spairport_network_channel", "?")).replace("GHz, ", "G/").replace("MHz", "")
                        sec = net.get("spairport_security_mode", "").replace("spairport_security_mode_", "").replace("_personal", "").upper()
                        sig = net.get("spairport_signal_noise") or sec or "Wi-Fi"
                        cur_wifi[ssid] = (ch, sig, True)
        except Exception:
            pass
        for k, (ch, sig, _) in list(_WB_CACHE["wifi"].items()):
            if k not in cur_wifi:
                _WB_CACHE["wifi"][k] = (ch, sig, False)
        _WB_CACHE["wifi"].update(cur_wifi)

        cur_bt = {}
        try:
            bt = json.loads(run_cmd(["system_profiler", "SPBluetoothDataType", "-json"], timeout=10) or "{}")
            bt_root = bt.get("SPBluetoothDataType", [{}])[0]
            for key, st in [("device_connected", "CONN"), ("device_not_connected", "PAIR")]:
                for item in bt_root.get(key, []):
                    for name, info in item.items():
                        bat = info.get("device_batteryLevelMain", "")
                        mtype = info.get("device_minorType", "")
                        sub = f"{mtype} {bat}".strip()
                        cur_bt[name] = (st, sub, True)
        except Exception:
            pass
        for k, (st, mn, _) in list(_WB_CACHE["bt"].items()):
            if k not in cur_bt:
                _WB_CACHE["bt"][k] = (st, mn, False)
        _WB_CACHE["bt"].update(cur_bt)

        try:
            p = subprocess.Popen(["dns-sd", "-B", "_services._dns-sd._udp", "local."], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, text=True)
            time.sleep(1.5)
            p.terminate()
            out, _ = p.communicate(timeout=2)
            for line in out.splitlines()[4:]:
                parts = line.split()
                if len(parts) >= 7 and parts[1] == "Add":
                    _WB_CACHE["iot"].add(parts[6])
        except Exception:
            pass
    finally:
        _WB_CACHE["ts"] = time.time()
        _WB_CACHE["loading"] = False


def get_wifi_bt_iot_cached():
    now = time.time()
    if not _WB_CACHE["loading"] and (now - _WB_CACHE["ts"] >= 10.0 or _WB_CACHE["ts"] == 0.0):
        _WB_CACHE["loading"] = True
        threading.Thread(target=_refresh_wb_cache, daemon=True).start()
    wifi_items = sorted(_WB_CACHE["wifi"].items(), key=lambda kv: (not kv[1][2], kv[0].lower()))
    bt_items = sorted(_WB_CACHE["bt"].items(), key=lambda kv: (not kv[1][2], kv[1][0] != "CONN", kv[0].lower()))
    iot_items = sorted(_WB_CACHE["iot"])
    return wifi_items, bt_items, iot_items


def render_house_map(rw, seen_nest, seen_lan):
    W = max(24, rw - 4)
    H = 9
    grid = [[" " for _ in range(W)] for _ in range(H)]
    col_grid = [["" for _ in range(W)] for _ in range(H)]
    used = set()

    def place(x, y, tok, color):
        x = max(0, min(W - len(tok), int(round(x))))
        y = max(0, min(H - 1, int(round(y))))
        for dy in (0, 1, -1, 2, -2):
            ny = y + dy
            if not (0 <= ny < H):
                continue
            for dx in (0, 1, -1, 2, -2, 3, -3, 4, -4):
                nx = x + dx
                if 0 <= nx <= W - len(tok) and all((nx + i, ny) not in used for i in range(-1, len(tok) + 1)):
                    for i, ch in enumerate(tok):
                        grid[ny][nx + i] = ch
                        col_grid[ny][nx + i] = color
                        used.add((nx + i, ny))
                    return (nx, ny)
        return None

    # Place ISP Router, Mac Studio, and Nest Hubs
    place(1, 0, "R.254", RED)
    place(2, 2, "MAC", BOLD + CYAN)

    meta_map = _WB_CACHE["lan_meta"]
    hub_pos = {}
    hub_anchors = [
        (W * 0.22, 1),   # Primary Nest Router (.1)
        (W * 0.72, 1),   # Hub 2 (.61)
        (W * 0.74, H - 2),  # Hub 3 (.30)
    ]
    hubs = []
    for ip, (role, mac, alive) in sorted(seen_nest.items()):
        if ip.startswith("192.168.1."):
            continue
        if ip == "192.168.86.1" or "Hub" in role or "Router" in role or mac[:8] in ("7c:2e:bd", "b0:2a:43"):
            rtt = (meta_map.get(ip) or {}).get("rtt_ms") or (5.0 if ip == "192.168.86.1" else 12.0)
            hubs.append((rtt, ip, mac))
    hubs.sort()
    for idx, (_, ip, mac) in enumerate(hubs[:3]):
        ax, ay = hub_anchors[idx]
        suf = ip.rsplit(".", 1)[-1]
        pos = place(ax, ay, f"H.{suf}", BOLD + YELLOW)
        if pos:
            hub_pos[mac[:14].lower()] = pos
            hub_pos[ip] = pos

    # Place Nest Speakers/Screens/TVs around their BSSID hub (or RTT ring)
    for ip, (role, mac, alive) in sorted(seen_nest.items()):
        if ip in hub_pos or ip.startswith("192.168.1."):
            continue
        m = meta_map.get(ip) or {}
        bssid = (m.get("bssid") or "")[:14].lower()
        rssi = m.get("rssi")
        rtt = m.get("rtt_ms")
        suf = ip.rsplit(".", 1)[-1]
        h_xy = hub_pos.get(bssid) or hub_pos.get("192.168.86.1") or (W * 0.22, 1)
        if rssi is not None:
            rad = max(2.0, min(6.0, (abs(rssi) - 35.0) / 8.0))
        elif rtt is not None:
            rad = max(2.0, min(W * 0.45, 2.0 + math.log1p(rtt) * 2.1))
        else:
            rad = 5.0
        ang = (sum(ord(c) for c in ip) % 360) * math.pi / 180.0
        place(h_xy[0] + rad * math.cos(ang), h_xy[1] + (rad * 0.5) * math.sin(ang), f"N.{suf}", GREEN if alive else DIM)

    # Place Smart Devices & Phones/Computers by RTT ring from Mac/Router
    all_lan = [(ip, role, cat, alive) for ip, (ifc, role, cat, alive) in seen_lan.items() if not ip.endswith(".254")]
    for ip, role, cat, alive in sorted(all_lan):
        m = meta_map.get(ip) or {}
        rtt = m.get("rtt_ms")
        suf = ip.rsplit(".", 1)[-1]
        tok = f"{'P' if cat == 'comp' else 'S'}.{suf}"
        clr = (MAGENTA if cat == "comp" else CYAN) if alive else DIM
        if rtt is not None:
            rad = max(3.0, min(W * 0.65, 2.5 + math.log1p(rtt) * 2.6))
        else:
            rad = W * 0.48
        ang = ((sum(ord(c) for c in ip) * 37) % 160 - 30) * math.pi / 180.0
        place(2 + rad * abs(math.cos(ang)), 2 + (rad * 0.35) * math.sin(ang) + 2, tok, clr)

    lines = [f"{BOLD}{GREEN}🏠 2D RF/RTT HOUSE MAP{RST}"]
    lines.append(f" {CYAN}┌{'─' * W}┐{RST}")
    for y in range(H):
        row_s = []
        cur_c = ""
        for x in range(W):
            c = col_grid[y][x]
            if c != cur_c:
                if cur_c:
                    row_s.append(RST)
                if c:
                    row_s.append(c)
                cur_c = c
            row_s.append(grid[y][x])
        if cur_c:
            row_s.append(RST)
        lines.append(f" {CYAN}│{RST}{''.join(row_s)}{CYAN}│{RST}")
    lines.append(f" {CYAN}└{'─' * W}┘{RST}")
    lines.append(f" {YELLOW}H{RST}=Hub {GREEN}N{RST}=Nest {MAGENTA}P{RST}=Phone/PC {CYAN}S{RST}=Smart {RED}R{RST}=ISP")
    return lines


def main():
    interval = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    cwd = os.getcwd()
    host = run_cmd(["hostname"]) or "localhost"
    prev_net, seen_procs = {}, {}
    worker_pools = {}
    seen_bandit_done, seen_ports, seen_apps = {}, {}, {}
    seen_nest, seen_lan, seen_ts = {}, {}, {}
    try:
        while True:
            cols = max(160, min(260, shutil.get_terminal_size((195, 48)).columns))
            lw = int((cols - 5) * 0.34)
            rw = int((cols - 5) * 0.22)
            fw = int((cols - 5) * 0.22)
            ww = (cols - 5) - lw - rw - fw
            now_hms = time.strftime("%H:%M:%S")

            ncpu, cpu_pct, mem_used, mem_tot, mem_pct, gpu_pct, disk_mbs, therm = get_machine_stats()
            if_stats, app_nets = get_if_and_app_net()
            tot_rx_kbs, tot_tx_kbs = 0.0, 0.0
            for iface, ipkts, ibytes, opkts, obytes in if_stats:
                _, p_ib, _, p_ob = prev_net.get(iface, (ipkts, ibytes, opkts, obytes))
                tot_rx_kbs += max(0.0, (ibytes - p_ib) / 1024.0 / interval)
                tot_tx_kbs += max(0.0, (obytes - p_ob) / 1024.0 / interval)
                prev_net[iface] = (ipkts, ibytes, opkts, obytes)

            # Build Left Column (2/3)
            left = []
            sum_path, summary = find_bandit_summary(cwd)
            left.append(f"{BOLD}{YELLOW}📁 PROJECT:{RST} {cwd[:lw-14]}")
            if summary:
                left.append(f"{BOLD}{'WORKER':24s} {'IT':>3s} {'VIOL':>6s} {'PAIRS':>7s} {'R':>5s} {'STAGE'}{RST}")
                for r in summary.get("running", []):
                    l = r.get("last") or {}
                    vc = GREEN if l.get("viol", 999) < 50 else (YELLOW if l.get("viol", 999) < 500 else RED)
                    left.append(f"{CYAN}{r['name'][:24]:24s}{RST} {str(l.get('it','-')):>3s} {vc}{str(l.get('viol','-')):>6s}{RST} {str(l.get('pairs','-')):>7s} {str(l.get('R','-')):>5s} {l.get('stage','init')[:12]}")
                for c in summary.get("completed", []):
                    seen_bandit_done[c["name"]] = c
                for cname, c in seen_bandit_done.items():
                    au = c.get("audit") or {}
                    st = f"{GREEN}PASS C={au.get('active_cfgs')} R={au.get('parts')}{RST}" if au.get("verified_pass") else f"{GRAY}rc={c.get('rc')}{RST}"
                    left.append(f"{DIM}{cname[:24]:24s} DONE{RST}  {st}")
            left.append(f"{CYAN}{'─' * lw}{RST}")

            ps_rows = get_ps_rows()
            gpu_pids = get_gpu_pids()
            gpu_ram_tot = sum(r[3] for r in ps_rows if r[0] in gpu_pids) or 1.0
            for wp in worker_pools.values():
                wp["live_pids"].clear()
                wp["live_cpu"], wp["live_ram"], wp["live_gpu"] = 0.0, 0.0, 0.0
            cur_pids = set()
            for pid, cpu, _, rss_gb, et, cmd in ps_rows[:16]:
                cur_pids.add(pid)
                seen_procs[pid] = True
                proj, task = parse_proc_label(cmd)
                tgrp = task.split()[0][:20] if proj in ("4CT", "Python", "C/C++") and task else task[:20]
                pkey = (proj, tgrp)
                wp = worker_pools.setdefault(pkey, {"pids": set(), "live_pids": set(), "live_cpu": 0.0, "live_ram": 0.0, "peak_ram": 0.0, "live_gpu": 0.0, "cpu_sec": 0.0, "task": task})
                wp["pids"].add(pid)
                wp["live_pids"].add(pid)
                wp["live_cpu"] += cpu
                wp["live_ram"] += rss_gb
                wp["task"] = task
                if pid in gpu_pids and gpu_pct > 0:
                    wp["live_gpu"] += gpu_pct * (rss_gb / gpu_ram_tot)
            for wp in worker_pools.values():
                wp["peak_ram"] = max(wp["peak_ram"], wp["live_ram"])
                wp["cpu_sec"] += (wp["live_cpu"] / 100.0) * interval
            tot_live_cpu = sum(w["live_cpu"] for w in worker_pools.values())
            tot_live_ram = sum(w["live_ram"] for w in worker_pools.values())
            tot_cput = sum(w["cpu_sec"] for w in worker_pools.values())
            fmt_ct = lambda s: f"{int(s//3600)}h{int((s%3600)//60):02d}m" if s >= 3600 else (f"{int(s//60)}m{int(s%60):02d}s" if s >= 60 else f"{int(s)}s")
            ordered_pools = sorted(worker_pools.items(), key=lambda kv: (len(kv[1]["live_pids"]) == 0, -kv[1]["live_cpu"], -kv[1]["cpu_sec"]))
            left.append(f"{BOLD}{BLUE}🖥  WORKERS ({len(cur_pids)} live/{len(seen_procs)} pids/{len(worker_pools)} pools | ΣCPU:{tot_live_cpu:.0f}% RAM:{tot_live_ram:.1f}G ΣT:{fmt_ct(tot_cput)}){RST}")
            left.append(f"{BOLD}{'RUN':>5s} {'CPU%':>5s} {'RAM(PK)':>10s} {'~GPU':>4s} {'ΣCPU-T':>7s} {'APP':13s} {'TASK'}{RST}")
            for (proj, tgrp), wp in ordered_pools:
                n_live, n_tot = len(wp["live_pids"]), len(wp["pids"])
                alive = n_live > 0
                lcpu, lram, pram, lgpu = wp["live_cpu"], wp["live_ram"], wp["peak_ram"], wp["live_gpu"]
                cc = (RED if lcpu > 90 else (GREEN if lcpu > 5 else GRAY)) if alive else DIM
                g_tag = f"{MAGENTA}{int(round(lgpu)):3d}%{RST}" if (alive and lgpu > 0) else f"{GRAY}{'  -':>4s}{RST}"
                run_txt = f"{n_live}/{n_tot}"
                run_tag = f"{GREEN if alive else DIM}{run_txt:>5s}{RST}"
                ram_tag = f"{lram:4.1f}/{pram:3.1f}G"
                left.append(f"{run_tag} {cc}{lcpu:5.1f}{RST} {ram_tag:>10s} {g_tag} {fmt_ct(wp['cpu_sec']):>7s} {YELLOW if alive else DIM}{proj[:13]:13s}{RST} {wp['task'][:max(8,lw-56)]}")
            left.append(f"{CYAN}{'─' * lw}{RST}")

            cur_ports = set()
            for port, pid, proj, task in get_listening_ports():
                cur_ports.add((port, proj))
                seen_ports[(port, proj)] = (pid, task, True)
            for k in list(seen_ports.keys()):
                if k not in cur_ports:
                    pid, task, _ = seen_ports[k]
                    seen_ports[k] = (pid, task, False)

            cur_apps = set()
            for _, nm, bin_b, bout_b in app_nets:
                cur_apps.add(nm)
                seen_apps[nm] = (bin_b, bout_b, True)
            for nm in list(seen_apps.keys()):
                if nm not in cur_apps:
                    bi, bo, _ = seen_apps[nm]
                    seen_apps[nm] = (bi, bo, False)

            left.append(f"{BOLD}{GREEN}🌐 LOCALHOST & APP TRAFFIC ({len(cur_ports)}/{len(seen_ports)} ports, {len(cur_apps)}/{len(seen_apps)} apps){RST}")
            for (port, proj), (pid, task, alive) in sorted(seen_ports.items(), key=lambda kv: (not kv[1][2], int(kv[0][0]) if kv[0][0].isdigit() else 99999)):
                if alive:
                    left.append(f"  {CYAN}localhost:{port:<6s}{RST} {YELLOW}{proj[:14]:14s}{RST} {GRAY}{task[:max(8,lw-34)]}{RST}")
                else:
                    left.append(f"  {DIM}localhost:{port:<6s} {proj[:14]:14s} [CLOSED] {task[:max(8,lw-43)]}{RST}")
            fmt = lambda b: f"{b/(1024*1024):5.1f}M" if b >= 1024*1024 else f"{b/1024:5.1f}K"
            for nm, (bin_b, bout_b, alive) in sorted(seen_apps.items(), key=lambda kv: (not kv[1][2], -(kv[1][0] + kv[1][1]))):
                if alive:
                    left.append(f"  {YELLOW}{nm[:20]:20s}{RST} {GREEN}↓{fmt(bin_b)}{RST} {BLUE}↑{fmt(bout_b)}{RST}")
                else:
                    left.append(f"  {DIM}{nm[:20]:20s} ↓{fmt(bin_b)} ↑{fmt(bout_b)} [IDLE]{RST}")

            # Build Right Column (1/3)
            right = []
            wifi_list, bt_list, iot_list = get_wifi_bt_iot_cached()
            ts_lines, nest_devs, lan_devs = get_lan_and_ts()

            cur_ts = set()
            for tline in ts_lines:
                tk = tline.split()[0] if tline.split() else tline
                cur_ts.add(tk)
                seen_ts[tk] = (tline, True)
            for tk in list(seen_ts.keys()):
                if tk not in cur_ts:
                    seen_ts[tk] = (seen_ts[tk][0], False)

            cur_nest = set()
            for ip, role, mac in nest_devs:
                cur_nest.add(ip)
                seen_nest[ip] = (role, mac, True)
            for ip in list(seen_nest.keys()):
                if ip not in cur_nest:
                    r, m, _ = seen_nest[ip]
                    seen_nest[ip] = (r, m, False)

            cur_lan = set()
            for ip, iface, role, cat in lan_devs:
                cur_lan.add(ip)
                seen_lan[ip] = (iface, role, cat, True)
            for ip in list(seen_lan.keys()):
                if ip not in cur_lan:
                    ifc, r, ct, _ = seen_lan[ip]
                    seen_lan[ip] = (ifc, r, ct, False)

            m_rx, m_tx = _WB_CACHE["mdns_bytes"]
            m_tag = f" {GREEN}↓{fmt_b(m_rx)}{RST} {BLUE}↑{fmt_b(m_tx)}{RST}" if (m_rx or m_tx) else ""
            right.append(f"{BOLD}{GREEN}🏠 IoT / mDNS ({len(iot_list)}){RST}{m_tag}")
            for svc in (iot_list or ["(scanning mDNS...)"]):
                sname, sdesc = format_iot_svc(svc)
                right.append(f"  {CYAN}{sname[:16]:16s}{RST} {GRAY}{sdesc[:max(4, rw - 21)]}{RST}" if sdesc else f"  {GRAY}{sname[:rw-4]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")

            right.append(f"{BOLD}{YELLOW}🔊 GOOGLE NEST ({len(seen_nest)}){RST}")
            for ip, (role, mac, alive) in sorted(seen_nest.items()):
                right.append(f"  {CYAN if alive else DIM}{ip:14s}{RST} {role[:max(10,rw-17)]}" if alive else f"  {DIM}{ip:14s} {role[:max(10,rw-17)]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")

            smart_items = [(ip, role, alive) for ip, (ifc, role, cat, alive) in seen_lan.items() if cat == "smart"]
            right.append(f"{BOLD}{GREEN}🔌 SMART DEVICES & ROUTERS ({len(smart_items)}){RST}")
            if not smart_items:
                right.append(f"  {GRAY}(sweeping 192.168.86/1.x...){RST}")
            for ip, role, alive in sorted(smart_items, key=lambda x: (not x[2], x[0])):
                rc_tag = GRAY if role.startswith("IoT/") else GREEN
                right.append(f"  {CYAN if alive else DIM}{ip:14s}{RST} {rc_tag if alive else DIM}{role[:max(8,rw-17)]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")

            comp_items = [(ip, role, alive) for ip, (ifc, role, cat, alive) in seen_lan.items() if cat == "comp"]
            right.append(f"{BOLD}{MAGENTA}💻 PHONES & COMPUTERS ({len(seen_ts) + len(comp_items)}){RST}")
            for tk, (tline, alive) in sorted(seen_ts.items(), key=lambda kv: (not kv[1][1], kv[0])):
                right.append(f"  {CYAN if alive else DIM}[TS]{RST} {tline[:rw-8]}" if alive else f"  {DIM}[TS] {tline[:rw-8]}{RST}")
            for ip, role, alive in sorted(comp_items, key=lambda x: (not x[2], x[0])):
                right.append(f"  {CYAN if alive else DIM}{ip:14s}{RST} {YELLOW if alive else DIM}{role[:max(8,rw-17)]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")

            right.append(f"{BOLD}{GREEN}📶 WI-FI IN RANGE ({len(wifi_list)}){RST}")
            if not wifi_list:
                right.append(f"  {GRAY}(scanning Wi-Fi...){RST}")
            for ssid_w, (ch, sig, alive) in wifi_list:
                right.append(f"  {CYAN if alive else DIM}{ssid_w[:14]:14s}{RST} {ch[:10]:10s} {sig[:max(4,rw-28)]}" if alive else f"  {DIM}{ssid_w[:14]:14s} {ch[:10]:10s} {sig[:max(4,rw-28)]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")

            right.append(f"{BOLD}{BLUE}🔵 BLUETOOTH ({len(bt_list)}){RST}")
            if not bt_list:
                right.append(f"  {GRAY}(scanning Bluetooth...){RST}")
            for bname, (bst, btype, alive) in bt_list:
                bc = (GREEN if bst == "CONN" else GRAY) if alive else DIM
                binfo = f" ({btype})" if btype else ""
                right.append(f"  {bc}[{bst}]{RST} {(bname + binfo)[:rw-10]}" if alive else f"  {DIM}[{bst}] {(bname + binfo)[:rw-10]}{RST}")
            right.append(f"{CYAN}{'─' * rw}{RST}")
            right.extend(render_house_map(rw, seen_nest, seen_lan))

            # Build Column 3 (Per-Machine Source <-> Dest Web & LAN Flows)
            flows = [f"{BOLD}{MAGENTA}🔀 PER-DEVICE SRC ↔ DST FLOWS{RST}"]
            dflows = _WB_CACHE["dev_flows"]
            if not dflows:
                flows.append(f"  {GRAY}(collecting socket flows...){RST}")
            for box_name, fdict in dflows.items():
                tot_rx = sum(v[0] for v in fdict.values())
                tot_tx = sum(v[1] for v in fdict.values())
                flows.append(f"{BOLD}{YELLOW}{box_name[:max(10,fw-16)]}{RST} {GREEN}↓{fmt_b(tot_rx)}{RST} {BLUE}↑{fmt_b(tot_tx)}{RST}")
                ordered_f = sorted(fdict.items(), key=lambda kv: (not kv[1][2], -(kv[1][0] + kv[1][1])))
                for fk, (rx_f, tx_f, f_alive) in ordered_f[:8]:
                    f_lbl = fk[:max(8, fw - 15)]
                    if f_alive:
                        flows.append(f"  {CYAN}{f_lbl:<{max(8,fw-15)}s}{RST} {GREEN}↓{fmt_b(rx_f):>4s}{RST} {BLUE}↑{fmt_b(tx_f):>4s}{RST}")
                    else:
                        flows.append(f"  {DIM}{f_lbl:<{max(8,fw-15)}s} ↓{fmt_b(rx_f):>4s} ↑{fmt_b(tx_f):>4s}{RST}")
                flows.append(f"{CYAN}{'─' * fw}{RST}")

            # Build Column 4 (Websites, Cloud & Media Services by Device)
            web_col = [f"{BOLD}{GREEN}🌐 WEBSITES & CLOUD BY DEVICE{RST}"]
            wsites = _WB_CACHE["web_sites"]
            if not wsites:
                web_col.append(f"  {GRAY}(resolving web services...){RST}")
            for w_dev, wdict in wsites.items():
                tot_rx = sum(v[0] for v in wdict.values())
                tot_tx = sum(v[1] for v in wdict.values())
                web_col.append(f"{BOLD}{YELLOW}{w_dev[:max(10,ww-16)]}{RST} {GREEN}↓{fmt_b(tot_rx)}{RST} {BLUE}↑{fmt_b(tot_tx)}{RST}")
                ordered_w = sorted(wdict.items(), key=lambda kv: (not kv[1][2], -(kv[1][0] + kv[1][1])))
                for wk, (rx_w, tx_w, w_alive) in ordered_w[:8]:
                    w_lbl = wk[:max(8, ww - 15)]
                    if w_alive:
                        web_col.append(f"  {GREEN}{w_lbl:<{max(8,ww-15)}s}{RST} {CYAN}↓{fmt_b(rx_w):>4s}{RST} {BLUE}↑{fmt_b(tx_w):>4s}{RST}")
                    else:
                        web_col.append(f"  {DIM}{w_lbl:<{max(8,ww-15)}s} ↓{fmt_b(rx_w):>4s} ↑{fmt_b(tx_w):>4s}{RST}")
                web_col.append(f"{CYAN}{'─' * ww}{RST}")

            # Double-buffered render
            out = ["\033[H"]
            out.append(f"{CYAN}╔{'═' * (cols - 2)}╗{RST}")
            hdr = f"{BOLD}{MAGENTA}⚡ STUDIO DASHBOARD{RST} {CYAN}{host}{RST} {now_hms} | {BOLD}Disk:{RST} {disk_mbs}MB/s | {BOLD}Therm:{RST} {GREEN}{therm}{RST} | {BOLD}Net:{RST} {GREEN}↓{tot_rx_kbs:.0f}{RST}/{BLUE}↑{tot_tx_kbs:.0f} KB/s{RST}"
            out.append(f"{CYAN}║{RST} {pad_vis(hdr, cols - 4)} {CYAN}║{RST}")
            mbar = f"{BOLD}CPU({ncpu}c):{RST} {meter(cpu_pct, 12)}  {BOLD}RAM({mem_used:.0f}/{mem_tot:.0f}G):{RST} {meter(mem_pct, 12, BLUE)}  {BOLD}GPU:{RST} {meter(gpu_pct, 10, MAGENTA)}"
            out.append(f"{CYAN}║{RST} {pad_vis(mbar, cols - 4)} {CYAN}║{RST}")
            out.append(f"{CYAN}╠{'═' * lw}╦{'═' * rw}╦{'═' * fw}╦{'═' * ww}╣{RST}")
            rows_n = max(len(left), len(right), len(flows), len(web_col))
            for i in range(rows_n):
                l_txt = pad_vis(left[i] if i < len(left) else "", lw)
                r_txt = pad_vis(right[i] if i < len(right) else "", rw)
                f_txt = pad_vis(flows[i] if i < len(flows) else "", fw)
                w_txt = pad_vis(web_col[i] if i < len(web_col) else "", ww)
                out.append(f"{CYAN}║{RST}{l_txt}{CYAN}║{RST}{r_txt}{CYAN}║{RST}{f_txt}{CYAN}║{RST}{w_txt}{CYAN}║{RST}")
            out.append(f"{CYAN}╚{'═' * lw}╩{'═' * rw}╩{'═' * fw}╩{'═' * ww}╝{RST}")

            sys.stdout.write("\n".join(out) + "\033[J\n")
            sys.stdout.flush()
            time.sleep(interval)
    except KeyboardInterrupt:
        print(f"\n{GRAY}Dashboard closed.{RST}")


if __name__ == "__main__":
    main()
