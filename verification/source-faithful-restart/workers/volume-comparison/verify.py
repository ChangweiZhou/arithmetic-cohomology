#!/usr/bin/env python3
"""Check this worker's actual tensor-region constructions; never run lake build."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from datetime import datetime, timezone

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_comments(text: str) -> str:
    out: list[str] = []
    index, depth = 0, 0
    while index < len(text):
        pair = text[index:index + 2]
        if pair == "/-":
            depth += 1
            index += 2
        elif pair == "-/" and depth:
            depth -= 1
            index += 2
        elif not depth and pair == "--":
            end = text.find("\n", index)
            index = len(text) if end == -1 else end
        else:
            if not depth or text[index] == "\n":
                out.append(text[index] if not depth else "\n")
            index += 1
    return "".join(out)


def imports(path: Path) -> list[str]:
    return [item for row in re.findall(r"^import ([A-Za-z0-9_. ]+)$",
                                      strip_comments(path.read_text()), re.M)
            for item in row.split()]


env = os.environ.copy()
env["LEAN_NUM_THREADS"] = "2"
env["LEAN_PATH"] = str(HERE)
env["XDG_CACHE_HOME"] = str(ROOT / ".cache-home")
records: list[dict] = []

modules = ("ActualHullApproximants", "PadicScalarHaar", "PadicMatrixHaar",
           "ActualHullDeterminantVolume", "ActualHullApproximantsAudit",
           "PadicDeterminantVolumeAudit")
reuse_compiled = "--reuse-compiled" in sys.argv[1:]
for module in modules:
    source = HERE / f"{module}.lean"
    text = strip_comments(source.read_text())
    forbidden = re.findall(r"\b(?:sorry|admit)\b|^\s*(?:axiom|opaque)\b", text, re.M)
    if forbidden:
        raise SystemExit(f"Unproved declaration/placeholder in {source}: {forbidden}")
    command = ["lake", "env", "lean", f"--root={HERE}",
               "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(source)]
    if not module.endswith("Audit"):
        command += ["-o", str(HERE / f"{module}.olean")]
    compiled = HERE / f"{module}.olean"
    fresh = compiled.exists() and compiled.stat().st_mtime >= source.stat().st_mtime
    for imported in imports(source):
        dependency = HERE / f"{imported}.olean"
        if dependency.exists() and compiled.exists():
            fresh = fresh and compiled.stat().st_mtime >= dependency.stat().st_mtime
    reused = reuse_compiled and not module.endswith("Audit") and fresh
    if not reused:
        with (HERE / f"{module}.log").open("w") as log:
            run = subprocess.run(command, cwd=ROOT, env=env, stdout=log,
                                 stderr=subprocess.STDOUT, check=False)
        exit_code = run.returncode
    else:
        # The standalone source was just compiled; fresh Audit imports below
        # inspect those exact declarations. Do not repeat unchanged checks.
        exit_code = 0
    record = {"module": module, "exit_code": exit_code,
              "source_sha256": sha256(source), "command": command,
              "log": f"{module}.log", "reused_prior_scoped_compilation": reused}
    if compiled.exists():
        record["olean_sha256"] = sha256(compiled)
    records.append(record)
    if exit_code:
        raise SystemExit(f"Lean failed: {module}; see {record['log']}")

audit = "\n".join((HERE / f"{module}.log").read_text()
                  for module in modules if module.endswith("Audit"))
axiom_rows = re.findall(r"depends on axioms:\s*\[([^]]*)\]", audit, re.S)
axioms = {token.strip() for row in axiom_rows for token in row.split(",") if token.strip()}
no_axiom_rows = re.findall(r"does not depend on any axioms", audit)
declaration_count = len(axiom_rows) + len(no_axiom_rows)
if declaration_count != 30 or not axioms <= ALLOWED_AXIOMS:
    raise SystemExit(f"Unexpected axiom audit: {declaration_count} declarations, {axioms}")

# Bind the actual arithmetic source closure used from the primary checkout.
pending = ["Iut.Concrete.LocalConstruct.Hull"]
bindings: dict[str, str] = {}
while pending:
    module = pending.pop()
    if module in bindings:
        continue
    source = ROOT / (module.replace(".", "/") + ".lean")
    if not source.exists():
        raise SystemExit(f"Missing actual arithmetic source: {source}")
    bindings[module] = sha256(source)
    pending.extend(name for name in imports(source) if name.startswith("Iut."))

paper_paths = [ROOT / "references" / name for name in
               ("iut2.pdf", "iut3.pdf", "Essential_Logical_Structure_of_IUT.pdf")]
result = {
    "completed_at": datetime.now(timezone.utc).isoformat(),
    "scope": "Actual nonarchimedean Phi/Xi hull approximants and proved p-adic determinant/Haar-volume bridge; no q-pilot membership or Corollary3.12 proof",
    "lean_toolchain": (ROOT / "lean-toolchain").read_text().strip(),
    "mathlib_commit": subprocess.check_output(["git", "rev-parse", "HEAD"],
        cwd=ROOT / ".lake/packages/mathlib", text=True).strip(),
    "records": records,
    "audited_declarations": declaration_count,
    "axioms": sorted(axioms),
    "direct_imports": {module: imports(HERE / f"{module}.lean") for module in modules},
    "actual_arithmetic_source_bindings": bindings,
    "papers": {str(path.relative_to(ROOT)): sha256(path) for path in paper_paths},
    "report_sha256": sha256(HERE / "SOURCE_VOLUME_DERIVATION.txt"),
    "full_lake_build": False,
}
(HERE / "verification-result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps({"exit_code": 0, "audited_declarations": declaration_count,
                  "axioms": sorted(axioms), "arithmetic_source_modules": len(bindings)}, indent=2))
