#!/usr/bin/env python3
"""
discord_progress.py - Zero-dependency Discord webhook progress & ETA reporter for long-running scripts.

Configuration (no secrets in code):
  1. Set environment variable DISCORD_WEBHOOK="https://discord.com/api/webhooks/..."
  2. Or put DISCORD_WEBHOOK=... in a gitignored `.env` file at the repository root.
  Optional env vars:
    DISCORD_INTERVAL   minimum seconds between in-place embed edits (default: 20)
    DISCORD_PING_DONE  "0" to disable the completion ping message (default: 1)
    DISCORD_DEBUG      "1" to print webhook errors to stderr

Usage:
    from discord_progress import DiscordProgress

    with DiscordProgress("ilps_e2c", total=56, detail="k=14..71") as dp:
        for i, k in enumerate(ks, 1):
            ...
            dp.update(i, detail=f"k={k} std={s:.2f}")
        dp.finish(f"All done: ok={allok}")
"""
from collections import deque
import json
import os
import socket
import sys
import time
import traceback
import urllib.error
import urllib.request


_REPO_ROOT = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))


def _load_dotenv_var(name: str) -> str:
    env_path = os.path.join(_REPO_ROOT, ".env")
    if not os.path.exists(env_path):
        return ""
    try:
        with open(env_path, encoding="utf-8") as f:
            for raw in f:
                line = raw.strip()
                if not line or line.startswith("#") or "=" not in line:
                    continue
                k, v = line.split("=", 1)
                if k.strip() == name:
                    val = v.strip()
                    if len(val) >= 2 and val[0] == val[-1] and val[0] in ("'", '"'):
                        val = val[1:-1]
                    return val
    except OSError:
        pass
    return ""


def get_webhook_url(explicit: str = "") -> str:
    return (explicit or os.environ.get("DISCORD_WEBHOOK", "") or _load_dotenv_var("DISCORD_WEBHOOK")).strip()


def fmt_duration(sec: float) -> str:
    if sec is None or sec < 0 or sec != sec or sec == float("inf"):
        return "n/a"
    s = int(round(sec))
    h, rem = divmod(s, 3600)
    m, s = divmod(rem, 60)
    if h >= 24:
        d, h = divmod(h, 24)
        return f"{d}d {h:02d}h {m:02d}m"
    if h > 0:
        return f"{h}h {m:02d}m {s:02d}s"
    if m > 0:
        return f"{m}m {s:02d}s"
    return f"{s}s"


def fmt_bar(done: float, total: float, width: int = 16) -> str:
    if not total or total <= 0:
        return ""
    frac = max(0.0, min(1.0, done / total))
    filled = int(round(frac * width))
    return f"[{'█' * filled}{'░' * (width - filled)}] {frac * 100:5.1f}%"


class DiscordProgress:
    """In-place updating Discord progress embed with elapsed time, rolling ETA, and event pings."""

    COLOR_RUNNING = 0x3498DB   # blue
    COLOR_OK = 0x2ECC71        # green
    COLOR_WARN = 0xF39C12      # amber
    COLOR_ERR = 0xE74C3C       # red

    def __init__(
        self,
        title: str,
        total: int = 0,
        detail: str = "",
        webhook_url: str = "",
        min_interval: float = None,
        ping_on_done: bool = None,
        unit: str = "steps",
    ):
        self.title = title
        self.total = total
        self.done = 0
        self.detail = detail
        self.unit = unit
        self.webhook_url = get_webhook_url(webhook_url)
        self.enabled = bool(self.webhook_url)
        self.debug = os.environ.get("DISCORD_DEBUG", "0") == "1"
        if min_interval is None:
            try:
                min_interval = float(os.environ.get("DISCORD_INTERVAL", "20"))
            except ValueError:
                min_interval = 20.0
        self.min_interval = max(2.0, min_interval)
        if ping_on_done is None:
            ping_on_done = os.environ.get("DISCORD_PING_DONE", "1") != "0"
        self.ping_on_done = ping_on_done

        self.start_time = time.time()
        self.last_push = 0.0
        self.message_id = None
        self.finished = False
        self.host = socket.gethostname()
        self._samples = deque(maxlen=40)  # (timestamp, done) for rolling ETA
        self._samples.append((self.start_time, 0))

    def _http(self, method: str, url: str, payload: dict):
        if not self.enabled:
            return None
        body = json.dumps(payload).encode("utf-8")
        req = urllib.request.Request(
            url,
            data=body,
            method=method,
            headers={
                "Content-Type": "application/json; charset=utf-8",
                "User-Agent": "ep64-progress/1.0",
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=8) as resp:
                raw = resp.read()
                return json.loads(raw.decode("utf-8")) if raw else {}
        except Exception as ex:
            if self.debug:
                print(f"[discord_progress] {method} failed: {ex}", file=sys.stderr)
            return None

    def estimate_eta(self, now: float = None):
        """Return (eta_seconds, rate_per_sec) or (None, None) when unavailable."""
        if not self.total or self.total <= 0 or self.done <= 0 or self.done >= self.total:
            return None, None
        now = now or time.time()
        elapsed = now - self.start_time
        if elapsed <= 0.05:
            return None, None
        overall_rate = self.done / elapsed

        # Blend with rolling window rate when we have enough recent progress
        rate = overall_rate
        if len(self._samples) >= 2:
            t0, d0 = self._samples[0]
            dt = now - t0
            dd = self.done - d0
            if dt >= 5.0 and dd > 0:
                rolling_rate = dd / dt
                rate = 0.5 * overall_rate + 0.5 * rolling_rate

        if rate <= 0:
            return None, None
        return (self.total - self.done) / rate, rate

    def _build_embed(self, status_label: str, color: int, detail: str = None, extra_fields=None) -> dict:
        now = time.time()
        elapsed = now - self.start_time
        det = self.detail if detail is None else detail
        eta_sec, rate = self.estimate_eta(now)

        fields = []
        if self.total and self.total > 0:
            bar = fmt_bar(self.done, self.total)
            fields.append({
                "name": "Progress",
                "value": f"`{bar}` ({self.done:,}/{self.total:,} {self.unit})",
                "inline": False,
            })
        elif self.done > 0:
            fields.append({
                "name": "Completed",
                "value": f"{self.done:,} {self.unit}",
                "inline": True,
            })

        fields.append({"name": "Elapsed", "value": fmt_duration(elapsed), "inline": True})
        if status_label == "Running":
            if eta_sec is not None:
                eta_ts = int(now + eta_sec)
                fields.append({
                    "name": "ETA",
                    "value": f"{fmt_duration(eta_sec)} (<t:{eta_ts}:R>)",
                    "inline": True,
                })
            else:
                fields.append({"name": "ETA", "value": "estimating...", "inline": True})
            if rate is not None and rate > 0:
                rate_str = f"{rate:.2f}/s" if rate >= 0.1 else f"{rate * 60:.2f}/min"
                fields.append({"name": "Rate", "value": rate_str, "inline": True})

        if extra_fields:
            for name, val, inline in extra_fields:
                fields.append({"name": str(name), "value": str(val)[:1024], "inline": bool(inline)})

        embed = {
            "title": f"[{status_label}] {self.title}"[:256],
            "color": color,
            "fields": fields[:25],
            "footer": {"text": f"host: {self.host} | ep64"},
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime(now)),
        }
        if det:
            embed["description"] = str(det)[:4000]
        return embed

    def _push_embed(self, embed: dict):
        if not self.enabled:
            return
        if self.message_id is None:
            sep = "&" if "?" in self.webhook_url else "?"
            res = self._http("POST", f"{self.webhook_url}{sep}wait=true", {"embeds": [embed]})
            if isinstance(res, dict) and res.get("id"):
                self.message_id = str(res["id"])
        else:
            base = self.webhook_url.split("?", 1)[0]
            res = self._http("PATCH", f"{base}/messages/{self.message_id}", {"embeds": [embed]})
            if res is None:
                # Message might have been deleted; recreate once
                self.message_id = None
                sep = "&" if "?" in self.webhook_url else "?"
                res2 = self._http("POST", f"{self.webhook_url}{sep}wait=true", {"embeds": [embed]})
                if isinstance(res2, dict) and res2.get("id"):
                    self.message_id = str(res2["id"])
        self.last_push = time.time()

    def start(self, detail: str = None):
        if detail is not None:
            self.detail = detail
        if self.enabled:
            self._push_embed(self._build_embed("Running", self.COLOR_RUNNING))
        return self

    def update(self, done: int = None, total: int = None, detail: str = None, force: bool = False, extra_fields=None):
        now = time.time()
        if done is not None:
            self.done = done
        if total is not None:
            self.total = total
        if detail is not None:
            self.detail = detail
        if not self._samples or self._samples[-1][1] != self.done:
            self._samples.append((now, self.done))
        if not self.enabled:
            return
        if force or (now - self.last_push >= self.min_interval):
            self._push_embed(self._build_embed("Running", self.COLOR_RUNNING, extra_fields=extra_fields))

    def alert(self, message: str):
        """Send a standalone ping/event message to Discord."""
        if not self.enabled:
            return
        self._http("POST", self.webhook_url, {"content": f"**[{self.title}]** {message}"[:1900]})

    def finish(self, summary: str = "", ok: bool = True, ping: bool = None, extra_fields=None):
        if self.finished:
            return
        self.finished = True
        if self.total and self.done < self.total and ok:
            self.done = self.total
        if summary:
            self.detail = summary
        if not self.enabled:
            return
        label = "Done" if ok else "Failed"
        color = self.COLOR_OK if ok else self.COLOR_ERR
        self._push_embed(self._build_embed(label, color, extra_fields=extra_fields))
        do_ping = self.ping_on_done if ping is None else ping
        if do_ping:
            elapsed = fmt_duration(time.time() - self.start_time)
            icon = "OK" if ok else "FAIL"
            msg = f"{icon} in {elapsed}" + (f" — {summary}" if summary else "")
            self.alert(msg)

    def __enter__(self):
        self.start()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        if exc_type is not None:
            tb = "".join(traceback.format_exception_only(exc_type, exc_val)).strip()
            self.finish(f"Crashed: `{tb}`", ok=False, ping=True)
            return False
        if not self.finished:
            self.finish("Completed", ok=True)
        return False


if __name__ == "__main__":
    # Quick self-test (sends a short 3-step test embed if DISCORD_WEBHOOK is configured)
    with DiscordProgress("discord_progress self-test", total=3, detail="Testing webhook", min_interval=2.0) as dp:
        print(f"Webhook enabled: {dp.enabled}")
        for i in range(1, 4):
            time.sleep(0.2)
            dp.update(i, detail=f"Step {i}/3", force=True)
        dp.finish("Self-test passed", ok=True, ping=False)
