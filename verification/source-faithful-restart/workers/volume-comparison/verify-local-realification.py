#!/usr/bin/env python3
"""Scoped check of the actual local realification; never run a full build.

Default: reuse just-compiled unchanged modules and freshly check the unique
axiom audit. --fresh recompiles all four owned source modules first.
"""
from __future__ import annotations

from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
RESTART = HERE.parents[1]
ROOT = HERE.parents[3]
SEARCH = [HERE, RESTART / "workers/shifts-she", RESTART / "workers/descent-ipl",
          RESTART / "workers/hull-quotient", RESTART, ROOT]
MODULES = ["ActualLocalRealification", "ActualLocalPrincipalSpan",
           "ActualGlobalLocalCoordinate", "ActualLocalMuRealification"]
AUDIT = "ActualLocalRealificationAudit"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def uncomment(text: str) -> str:
    result, i, depth = [], 0, 0
    while i < len(text):
        pair = text[i:i + 2]
        if pair == "/-":
            depth += 1
            i += 2
        elif pair == "-/" and depth:
            depth -= 1
            i += 2
        elif not depth and pair == "--":
            end = text.find("\n", i)
            i = len(text) if end == -1 else end
        else:
            if not depth or text[i] == "\n":
                result.append(text[i] if not depth else "\n")
            i += 1
    return "".join(result)


def imports(path: Path) -> list[str]:
    return [name for row in re.findall(r"^import ([A-Za-z0-9_. ]+)$",
                                       uncomment(path.read_text()), re.M)
            for name in row.split()]


def source_for(module: str) -> Path:
    relative = module.replace(".", "/") + ".lean"
    for directory in SEARCH:
        candidate = directory / relative
        if candidate.exists():
            return candidate
    for package in (ROOT / ".lake/packages").iterdir():
        candidate = package / relative
        if candidate.exists():
            return candidate
    raise SystemExit(f"Missing source binding: {module}")


env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "2"
env["LEAN_PATH"] = ":".join(str(path) for path in SEARCH[:-1])
env["XDG_CACHE_HOME"] = str(ROOT / ".cache-home")
records = []
for module in MODULES + [AUDIT]:
    source = source_for(module)
    compiled = source.with_suffix(".olean")
    fresh = compiled.exists() and compiled.stat().st_mtime >= source.stat().st_mtime
    for imported in imports(source):
        if imported != "Mathlib" and not imported.startswith("Mathlib."):
            dependency = source_for(imported).with_suffix(".olean")
            fresh = fresh and dependency.exists()
            if fresh:
                fresh = compiled.stat().st_mtime >= dependency.stat().st_mtime
    reuse = "--fresh" not in sys.argv[1:] and module != AUDIT and fresh
    reuse_audit = False
    if module == AUDIT and "--reuse-audit" in sys.argv[1:]:
        log = HERE / f"{module}.log"
        dependencies = [source_for(name).with_suffix(".olean") for name in imports(source)]
        reuse_audit = (log.exists() and log.stat().st_mtime >= source.stat().st_mtime
                       and all(dep.exists() and log.stat().st_mtime >= dep.stat().st_mtime
                               for dep in dependencies))
        reuse = reuse_audit
    command = ["lake", "env", "lean", f"--root={HERE}",
               "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(source)]
    if module != AUDIT:
        command.extend(["-o", str(compiled)])
    if not reuse:
        with (HERE / f"{module}.log").open("w") as log:
            run = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                 stderr=subprocess.STDOUT)
        if run.returncode:
            raise SystemExit(f"Lean failed for {module}; see {module}.log")
    record = {"module": module, "source_sha256": sha(source), "command": command,
              "reused_prior_scoped_compilation": reuse and module != AUDIT,
              "reused_just_completed_axiom_audit": reuse_audit, "exit_code": 0}
    if compiled.exists():
        record["olean_sha256"] = sha(compiled)
    records.append(record)

audit = (HERE / f"{AUDIT}.log").read_text()
rows = re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit, re.S)
axioms = {item.strip() for row in rows for item in row.split(",") if item.strip()}
count = len(rows) + len(re.findall("does not depend on any axioms", audit))
assert count == 23, (count, audit)
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms

# Bind every non-Mathlib imported source, including the actual mathematical
# bodies ported by the other workers. Reject new logical placeholders.
closure = {}
pending = MODULES + [AUDIT]
while pending:
    module = pending.pop()
    if module in closure or module == "Mathlib" or module.startswith("Mathlib."):
        continue
    source = source_for(module)
    code = uncomment(source.read_text())
    forbidden = re.findall(r"\b(?:sorry|admit)\b|^\s*(?:axiom|opaque)\b", code, re.M)
    assert not forbidden, (module, forbidden)
    closure[module] = {"path": str(source), "source_sha256": sha(source)}
    pending.extend(imports(source))

result = {
    "completed_at": datetime.now(timezone.utc).isoformat(),
    "scope": "Actual same-base local realification and correct fixed-stage-mu commuting triangle; explicitly parameterized global coordinate functor, not yet native rho_v normalization or marked cQ3 realization",
    "records": records,
    "audited_declarations": count,
    "axioms": sorted(axioms),
    "source_bindings": closure,
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_commit": subprocess.check_output(["git", "rev-parse", "HEAD"],
        cwd=ROOT / ".lake/packages/mathlib", text=True).strip(),
    "paper": {"path": str(ROOT / "references/FrdI.pdf"),
              "sha256": sha(ROOT / "references/FrdI.pdf"),
              "source_binding": "Proposition5.3, p103 (text and full rendered page inspected)"},
    "full_lake_build": False,
}
(HERE / "local-realification-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"exit_code": 0, "audited_declarations": count,
                  "axioms": sorted(axioms), "source_modules": len(closure)}, indent=2))
