#!/usr/bin/env python3
"""Read-only, loopback dashboard for the four IUT workers. No dependencies."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
WORKERS = (
    ("hull-quotient", "Original Θ-output family and determinants", "critical_hull_quotient"),
    ("shifts-she", "Original q marking through log shifts", "critical_shifts_she"),
    ("volume-comparison", "Archimedean and all-place assembly", "restart_genuine_inventory"),
    ("descent-ipl", "Coordinator: end-to-end integration", "root"),
)
EXTENSIONS = {".txt", ".lean", ".log", ".json", ".md"}


def utcnow():
    return datetime.now(timezone.utc).isoformat()


def read_json(path):
    try:
        value = json.loads(path.read_text())
        return value if isinstance(value, dict) else None
    except (OSError, ValueError):
        return None


def audit_summary(directory):
    """Expose recorded audit evidence; never infer an arithmetic proof from it."""
    candidates = sorted(
        set(directory.glob("*verification*.json")) | set(directory.glob("*result*.json")),
        key=lambda p: p.stat().st_mtime, reverse=True,
    )
    for path in candidates:
        record = read_json(path)
        if not record:
            continue
        rows = record.get("records", record.get("modules", []))
        count = record.get("named_declarations_audited", record.get("audited_declarations"))
        if count is None and isinstance(rows, list):
            count = sum(r.get("audited_declarations", 0) for r in rows if isinstance(r, dict))
        if not isinstance(count, int) or count <= 0:
            continue
        passed = record.get("status") == "pass" or (
            bool(rows) and all(isinstance(r, dict) and r.get("exit_code", r.get("returncode")) == 0 for r in rows)
            and (not record.get("audit") or record["audit"].get("returncode") == 0)
        )
        bindings = []
        source_hash = record.get("source_sha256")
        if isinstance(source_hash, str):
            sources = [p for p in directory.glob("*.lean") if "audit" not in p.name.lower()]
            if len(sources) == 1:
                bindings.append((sources[0], source_hash))
        elif isinstance(source_hash, dict):
            bindings += [(directory / k, v) for k, v in source_hash.items()]
        bound_rows = list(rows) if isinstance(rows, list) else []
        if isinstance(record.get("audit"), dict):
            bound_rows.append(record["audit"])
        for row in bound_rows:
            if isinstance(row, dict) and isinstance(row.get("source_sha256"), str):
                module = row.get("module", "")
                explicit = row.get("source", row.get("source_path"))
                source = Path(explicit) if isinstance(explicit, str) else Path(module + ".lean")
                bindings.append((source if source.is_absolute() else directory / source,
                                 row["source_sha256"]))
        matches = None
        if bindings:
            try:
                matches = all(
                    p.resolve().is_relative_to(directory.parent.resolve())
                    and hashlib.sha256(p.read_bytes()).hexdigest() == digest
                    for p, digest in bindings
                )
            except (OSError, TypeError):
                matches = False
        return {
            "file": path.name, "declarations": count, "recorded_pass": passed,
            "sources_match": matches, "scope": record.get("scope", "See the audit record for scope."),
            "modified_at": datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(),
        }
    return None


class Monitor:
    def __init__(self, workers_root=None, seed_path=None, health_path=None):
        self.root = workers_root or HERE.parent / "workers"
        self.seed_path = seed_path or HERE / "worker-seed.json"
        self.health_path = health_path or self.seed_path.parent / "worker-health.json"

    def snapshot(self):
        seeds = read_json(self.seed_path) or {}
        health = read_json(self.health_path) or {}
        health_enabled = health.get("enabled") is True
        try:
            checked = datetime.fromisoformat(health["checked_at"])
            health_age = max(0, (datetime.now(timezone.utc) - checked).total_seconds())
        except (KeyError, TypeError, ValueError):
            health_age = None
        overdue = health_enabled and (health_age is None or health_age > 360)
        runtime_workers = health.get("workers", {})
        if not isinstance(runtime_workers, dict):
            runtime_workers = {}
        workers = []
        for number, (key, title, agent) in enumerate(WORKERS, 1):
            folder = self.root / key
            status_path = folder / "status.json"
            reported = read_json(status_path)
            status = reported or seeds.get(key, {})
            artifacts = []
            if folder.exists():
                for path in folder.iterdir():
                    if path.is_file() and path.suffix in EXTENSIONS and path.name != "status.json":
                        artifacts.append({
                            "name": path.name,
                            "modified_at": datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(),
                            "size": path.stat().st_size,
                        })
            artifacts.sort(key=lambda x: x["modified_at"], reverse=True)
            state = status.get("state", "unknown")
            if state not in {"running", "completed", "needs_input", "queued", "unknown"}:
                state = "unknown"
            runtime = runtime_workers.get(key, {})
            if not isinstance(runtime, dict):
                runtime = {}
            runtime_state = runtime.get("runtime_state")
            phase = status.get("phase", "Awaiting a worker report")
            if health_enabled:
                if runtime_state == "errored":
                    state = "needs_input"
                    phase = "Worker stopped: " + runtime.get("reason", "Runtime error")
                elif runtime_state == "retrying":
                    state = "queued"
                    phase = "Recovery pending: " + runtime.get("reason", "Resuming saved work")
                elif runtime_state == "unavailable":
                    state = "unknown"
                    phase = "Runtime visibility unavailable; previous report follows"
                elif state == "running" and runtime_state in {"completed", "not_assigned"}:
                    state = "unknown"
                    phase = "No active worker turn; assignment outcome requires review"
                elif state == "running" and (overdue or not runtime_state):
                    state = "unknown"
                    phase = "Runtime check overdue or unavailable; previous report follows"
            workers.append({
                "id": key, "number": number, "title": title, "agent": runtime.get("agent") or agent,
                "state": state, "phase": phase,
                "summary": status.get("summary", "No worker update has been recorded yet."),
                "remaining": status.get("remaining", "Arithmetic application remains open."),
                "updated_at": status.get("updated_at"),
                "status_source": "worker report" if reported else "coordinator snapshot",
                "status_read_error": status_path.exists() and reported is None,
                "last_artifact_at": artifacts[0]["modified_at"] if artifacts else None,
                "artifacts": artifacts,
                "audit": audit_summary(folder),
                "runtime": runtime,
            })
        return {
            "observed_at": utcnow(), "poll_seconds": 2, "stale_after_seconds": 600,
            "proof_status": "unverified",
            "proof_note": "Corollary 3.12 remains unverified. A completed worker pass or an audit pass does not close the arithmetic proof.",
            "workers": workers,
            "health": {"enabled": health_enabled, "checked_at": health.get("checked_at"),
                       "overdue": overdue, "automation_id": health.get("automation_id")},
        }

    def artifact(self, key, name):
        if key not in {w[0] for w in WORKERS}:
            return None
        base = (self.root / key).resolve()
        path = (base / name).resolve()
        if not path.is_relative_to(base) or not path.is_file() or path.suffix not in EXTENSIONS:
            return None
        return path


class Handler(BaseHTTPRequestHandler):
    monitor = Monitor()

    def do_GET(self):
        route = urlsplit(self.path).path
        if route == "/api/status":
            self.respond(json.dumps(self.monitor.snapshot()).encode(), "application/json; charset=utf-8")
        elif route in {"/", "/index.html", "/app.js", "/style.css"}:
            name = "index.html" if route == "/" else route[1:]
            content_type = {"index.html": "text/html", "app.js": "text/javascript", "style.css": "text/css"}[name]
            self.respond((HERE / name).read_bytes(), content_type + "; charset=utf-8")
        elif route.startswith("/artifact/"):
            parts = route.split("/", 3)
            path = self.monitor.artifact(unquote(parts[2]), unquote(parts[3])) if len(parts) == 4 else None
            if path:
                self.respond(path.read_bytes(), "text/plain; charset=utf-8")
            else:
                self.send_error(404)
        else:
            self.send_error(404)

    def respond(self, content, content_type):
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(content)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Content-Security-Policy", "default-src 'self'; connect-src 'self'; style-src 'self'; script-src 'self'; frame-ancestors 'self'")
        self.end_headers()
        self.wfile.write(content)

    def log_message(self, format, *args):
        if args and str(args[1] if len(args) > 1 else "").startswith("4"):
            super().log_message(format, *args)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    print(f"MONITOR_URL=http://127.0.0.1:{server.server_port}", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
