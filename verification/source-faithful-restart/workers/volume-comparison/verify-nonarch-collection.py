#!/usr/bin/env python3
"""Check only the new actual nonarch collection and its unique audit.

By default the unchanged separately compiled source is reused. --fresh
recompiles it. No previous audit or full lake build is invoked.
"""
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
          RESTART / "workers/hull-quotient", RESTART]
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "2"
env["LEAN_PATH"] = ":".join(str(path) for path in SEARCH)
env["XDG_CACHE_HOME"] = str(ROOT / ".cache-home")
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
records = []
for module in ["ActualNonarchGlobalCollection", "ActualNonarchGlobalCollectionAudit"]:
    source = HERE / f"{module}.lean"
    compiled = source.with_suffix(".olean")
    reuse = ("--fresh" not in sys.argv[1:] and not module.endswith("Audit")
             and compiled.exists() and compiled.stat().st_mtime >= source.stat().st_mtime)
    command = ["lake", "env", "lean", f"--root={HERE}",
               "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(source)]
    if not module.endswith("Audit"):
        command += ["-o", str(compiled)]
    if not reuse:
        with (HERE / f"{module}.log").open("w") as log:
            run = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                 stderr=subprocess.STDOUT)
        assert run.returncode == 0, f"{module} failed; inspect {module}.log"
    record = {"module": module, "command": command, "exit_code": 0,
              "source_sha256": sha(source), "reused_scoped_compilation": reuse}
    if compiled.exists():
        record["olean_sha256"] = sha(compiled)
    records.append(record)
audit = (HERE / "ActualNonarchGlobalCollectionAudit.log").read_text()
rows = re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit, re.S)
axioms = {item.strip() for row in rows for item in row.split(",") if item.strip()}
count = len(rows) + len(re.findall("does not depend on any axioms", audit))
assert count == 11, count
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
bindings = {}
for module, directory in [
    ("ActualNativeLocalization", HERE), ("ActualLocalMuRealification", HERE),
    ("SourceFrobenioidFormalQuotient", SEARCH[3]),
    ("SourceFrobenioidStructurePoly", SEARCH[3]),
    ("SourceLocalGlobalCollections", RESTART),
]:
    source = directory / f"{module}.lean"
    compiled = source.with_suffix(".olean")
    assert compiled.stat().st_mtime >= source.stat().st_mtime, module
    bindings[module] = {"source_path": str(source), "source_sha256": sha(source),
                        "olean_sha256": sha(compiled)}
result = {
    "completed_at": datetime.now(timezone.utc).isoformat(),
    "scope": "Actual nonarch DecoratedCollections on genuine local-mu/global arithmetic Frobenioids and derived native localizations, for actual finite-support top-orbit local B_w; not the original marked Theta output or arbitrary archimedean Xi assembly",
    "records": records, "audited_declarations": count, "axioms": sorted(axioms),
    "input_kernel_bindings": bindings,
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_commit": subprocess.check_output(["git", "rev-parse", "HEAD"],
        cwd=ROOT / ".lake/packages/mathlib", text=True).strip(),
    "source_binding": "IUT III Remark3.9.5(ix), cQ3 lc-gl1--3/fQ1--2, pp141--142; actual nonarch gluing portion",
    "full_lake_build": False,
}
(HERE / "nonarch-collection-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"exit_code": 0, "audited_declarations": count,
                  "axioms": sorted(axioms), "full_lake_build": False}, indent=2))
