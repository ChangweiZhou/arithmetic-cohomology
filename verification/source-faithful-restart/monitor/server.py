#!/usr/bin/env python3
"""Read-only, loopback dashboard for the four IUT workers. No dependencies."""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import re
import subprocess
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from urllib.parse import unquote, urlsplit

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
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
        current_path = self.seed_path.parent / "current-progress.json"
        current = read_json(current_path)
        if current and self.root.resolve() == (HERE.parent / "workers").resolve():
            return self.current_snapshot(current)
        return self.legacy_snapshot()

    def current_snapshot(self, current):
        # Runtime snapshots are observations, not a process-monitoring service.
        observed = current.get("runtime_checked_at")
        try:
            age = max(0, (datetime.now(timezone.utc) - datetime.fromisoformat(observed)).total_seconds())
        except (TypeError, ValueError):
            age = float("inf")
        compiler = self.compiler_state()
        evidence = self.current_evidence()
        health = read_json(self.health_path) or {}
        health_enabled = health.get("enabled") is True
        try:
            health_age = max(0, (datetime.now(timezone.utc) - datetime.fromisoformat(health["checked_at"])).total_seconds())
        except (KeyError, TypeError, ValueError):
            health_age = float("inf")
        health_overdue = health_enabled and health_age > health.get("overdue_after_seconds", 360)
        workers = []
        for number, item in enumerate(current.get("workers", []), 1):
            item = dict(item)
            key = item["id"]
            folder = self.root / item.get("folder", key)
            artifacts = []
            for path in folder.glob("Local*"):
                if path.is_file() and path.suffix in EXTENSIONS:
                    artifacts.append({"name": path.name, "modified_at": datetime.fromtimestamp(path.stat().st_mtime, timezone.utc).isoformat(), "size": path.stat().st_size})
            artifacts.sort(key=lambda a: a["modified_at"], reverse=True)
            report = read_json(folder / "status.json") or read_json(self.seed_path.parent / "runtime" / (key + ".json"))
            stamp = (report or {}).get("updated_at", observed)
            try: report_age = max(0, (datetime.now(timezone.utc) - datetime.fromisoformat(stamp)).total_seconds())
            except (TypeError, ValueError): report_age = float("inf")
            if report:
                for field in ("phase", "summary", "remaining"):
                    if field in report: item[field] = report[field]
            runtime = (report or {}).get("state", item.get("runtime_state", "unknown"))
            state = "completed" if runtime == "completed" else "needs_input" if runtime == "needs_input" else "queued" if runtime == "waiting" and report_age <= 600 else "running" if runtime in {"running", "working"} and report_age <= 600 else "unknown"
            owned_jobs = [j for j in compiler.get("jobs", []) if report and report.get("runner_pid") and j.get("parent_pid") == report["runner_pid"]]
            reason = "Worker-written progress report" if report else "Saved coordinator snapshot; no worker feed yet"
            checked_at = stamp
            if owned_jobs:
                state = "running"; runtime = "checking"; checked_at = utcnow()
                item["phase"] = "Checking " + " + ".join(j["module"] for j in owned_jobs)
                reason = "Live compiler PID observed on this refresh; worker report age remains separate"
            elif runtime == "checking":
                state = "unknown"; reason = "Reported checker has no visible compiler; awaiting worker transition"
            elif report_age > 600:
                reason += "; report overdue, current agent execution unconfirmed"
            if key == "descent-ipl":
                state = "running" if compiler["active"] else "unknown"
                item["phase"] = ("Checking " + compiler["module"]) if compiler["active"] else "No visible Lean compiler; queue state needs review"
                runtime = "checking" if compiler["active"] else "unavailable"
                checked_at = utcnow() if compiler["active"] else stamp
                reason = "Compiler process observed on each refresh" if compiler["active"] else "No visible compiler; not a claim that agents stopped"
            observation = health.get("workers", {}).get(key, {}) if health_enabled else {}
            if observation:
                runtime = observation.get("runtime_state", "unavailable")
                checked_at = observation.get("checked_at", health.get("checked_at"))
                reason = observation.get("reason", "Agent runtime observation")
                if health_overdue:
                    state = "unknown"
                    reason = "Agent runtime observation overdue; " + reason
                elif runtime in {"errored", "unavailable"}:
                    state = "needs_input" if runtime == "errored" else "unknown"
                elif runtime == "retrying":
                    state = "queued"
                elif runtime == "running":
                    state = "completed" if (report or {}).get("state") == "completed" else "queued" if (report or {}).get("state") in {"queued", "waiting"} else "running"
                elif runtime == "completed":
                    state = "completed" if (report or {}).get("state") == "completed" else "queued" if (report or {}).get("state") in {"queued", "waiting"} else "unknown"
                    if state == "unknown":
                        reason += "; finished agent turn needs assignment-scope review"
            entries = [r for r in evidence.get("components", []) if r["folder"] == item.get("folder", key)]
            count = sum(r["printed_axiom_audits"] for r in entries)
            item.update(number=number, state=state, updated_at=stamp, status_source="worker progress feed" if report else "coordinator snapshot", status_read_error=False,
                        last_artifact_at=artifacts[0]["modified_at"] if artifacts else None, artifacts=artifacts,
                        audit={"declarations": count, "recorded_pass": bool(entries), "sources_match": True, "scope": "Current source/log matched local component audits; dependencies are not a fresh full-closure certificate."} if entries else None,
                        runtime={"runtime_state": runtime, "checked_at": checked_at, "reason": reason})
            workers.append(item)
        return {"observed_at": utcnow(), "poll_seconds": 3, "stale_after_seconds": 600,
                "proof_status": "unverified", "proof_note": "Stage 1 gates A–D remain open. Checked components and finished assignments do not establish Corollary 3.12 or ABC.",
                "workers": workers, "gates": current.get("gates", []), "evidence": evidence, "compiler": compiler,
                "health": {"enabled": health_enabled, "checked_at": health.get("checked_at", observed), "overdue": health_overdue if health_enabled else age > 600, "mode": "agent_runtime_and_worker_reports" if health_enabled else "worker_progress_and_live_compilers"}}

    @staticmethod
    def compiler_state():
        try:
            result = subprocess.run(["/bin/ps", "-axo", "pid,ppid,etime,command"], capture_output=True, text=True, timeout=2)
            if result.returncode:
                return {"active": False, "visibility": "unavailable", "module": ""}
            jobs = []
            for line in result.stdout.splitlines():
                if "/bin/lean --root=" + str(REPO) not in line:
                    continue
                module = re.search(r"/([^/\s]+)\.lean(?:\s|$)", line)
                parts = line.strip().split(None, 3)
                jobs.append({"pid": int(parts[0]), "parent_pid": int(parts[1]), "elapsed": parts[2], "module": module.group(1) if module else "Lean target"})
            return {"active": bool(jobs), "active_count": len(jobs), "visibility": "observed", "module": " + ".join(j["module"] for j in jobs), "jobs": jobs}
        except (OSError, subprocess.TimeoutExpired, ValueError):
            return {"active": False, "visibility": "unavailable", "module": ""}

    @staticmethod
    def current_evidence():
        here = HERE.parent / "local-continuation-20261020"
        try:
            spec = importlib.util.spec_from_file_location("iut_monitor_audit", here / "audit.py")
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            result = module.inspect()
            records = []
            for path in module.record_files(here):
                value = read_json(path)
                if value:
                    records.extend(value.get("checks", [value]))
            latest = module.latest_records(records)
            components = []
            for row in result["components"]:
                name = row["module"]
                if not name.startswith("Local"):
                    continue
                record = latest[name]
                folder = Path(record["source"]).parent.name
                if folder not in {"shifts-she", "hull-quotient", "descent-ipl"}:
                    continue
                components.append(dict(row, folder=folder, finished_at=record.get("finished_at", record.get("completed_at"))))
            return {"components": components, "printed_axiom_audits": sum(r["printed_axiom_audits"] for r in components),
                    "problems": result["problems"], "scope": "Saved current-source/log matched local checks only; no complete gate or dependency-closure certificate."}
        except (OSError, ValueError, KeyError, TypeError, ImportError) as error:
            return {"components": [], "printed_axiom_audits": 0, "problems": [str(error)], "scope": "Evidence unavailable"}

    def legacy_snapshot(self):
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
