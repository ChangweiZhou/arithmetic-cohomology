#!/usr/bin/env python3
"""Compile/audit ONLY the new native-localization file and its unique audit."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
RESTART = HERE.parents[1]
ROOT = HERE.parents[3]
SEARCH = [HERE, RESTART / "workers/descent-ipl", RESTART / "workers/shifts-she",
          RESTART / "workers/hull-quotient", RESTART]
env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "2"
env["LEAN_PATH"] = ":".join(str(path) for path in SEARCH)
env["XDG_CACHE_HOME"] = str(ROOT / ".cache-home")
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
records = []
for module in ["ActualNativeLocalization", "ActualNativeLocalizationAudit"]:
    source = HERE / f"{module}.lean"
    command = ["lake", "env", "lean", f"--root={HERE}",
               "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(source)]
    if not module.endswith("Audit"):
        command += ["-o", str(HERE / f"{module}.olean")]
    with (HERE / f"{module}.log").open("w") as log:
        run = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                             stderr=subprocess.STDOUT)
    assert run.returncode == 0, f"{module} failed; inspect {module}.log"
    record = {"module": module, "command": command, "exit_code": 0,
              "source_sha256": sha(source)}
    compiled = source.with_suffix(".olean")
    if compiled.exists():
        record["olean_sha256"] = sha(compiled)
    records.append(record)
audit = (HERE / "ActualNativeLocalizationAudit.log").read_text()
rows = re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit, re.S)
axioms = {item.strip() for row in rows for item in row.split(",") if item.strip()}
count = len(rows) + len(re.findall("does not depend on any axioms", audit))
assert count == 12, count
assert axioms <= {"propext", "Classical.choice", "Quot.sound"}, axioms
bindings = {}
for module, directory in [
    ("ActualCompletionTower", SEARCH[1]),
    ("ActualLocalFieldRealization", SEARCH[1]),
    ("ActualGlobalLocalCoordinate", HERE),
    ("ActualLocalPrincipalSpan", HERE),
]:
    source = directory / f"{module}.lean"
    compiled = source.with_suffix(".olean")
    assert compiled.stat().st_mtime >= source.stat().st_mtime, module
    bindings[module] = {"source_path": str(source), "source_sha256": sha(source),
                        "olean_sha256": sha(compiled)}
bindings["Iut.Concrete.LocalConstruct.Arithmetic"] = {
    "source_sha256": sha(ROOT / "Iut/Concrete/LocalConstruct/Arithmetic.lean"),
    "olean_sha256": sha(ROOT / ".lake/build/lib/lean/Iut/Concrete/LocalConstruct/Arithmetic.olean")}
result = {
    "completed_at": datetime.now(timezone.utc).isoformat(),
    "scope": "Native rho coordinate normalization from actual ramification and actual completion-extension degree; no q containment or Corollary3.12 conclusion",
    "records": records, "audited_declarations": count, "axioms": sorted(axioms),
    "input_kernel_bindings": bindings,
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_commit": subprocess.check_output(["git", "rev-parse", "HEAD"],
        cwd=ROOT / ".lake/packages/mathlib", text=True).strip(),
    "paper": {"path": str(ROOT / "references/iut1.pdf"),
              "sha256": sha(ROOT / "references/iut1.pdf"),
              "source_binding": "IUT I Example3.5(i), p84, full text and rendered page inspected"},
    "full_lake_build": False,
}
(HERE / "native-localization-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"exit_code": 0, "audited_declarations": count,
                  "axioms": sorted(axioms), "full_lake_build": False}, indent=2))
