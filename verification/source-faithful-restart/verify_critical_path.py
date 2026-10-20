#!/usr/bin/env python3
"""Verify source categorical mechanisms separately from the arithmetic prerequisites.

This is not an arithmetic APT/IPL/SHE proof or a full IUT build. The existing
15-module audit is checked for unchanged source bindings, not rerun here.
"""

from pathlib import Path
import hashlib
import json
import os
import re

import verify as baseline


HERE = Path(__file__).resolve().parent
MODULES = (
    "SourceFunctorialDescent",
    "SourceLocalGlobalCollections",
    "SourceIPLPath",
)


def main() -> None:
    prior_path = HERE / "verification-result.json"
    prior = json.loads(prior_path.read_text())
    for record in prior["records"]:
        is_audit = "audit_source_sha256" in record
        key = "audit_source_sha256" if is_audit else "source_sha256"
        source = HERE / f"{record['module']}.lean"
        if hashlib.sha256(source.read_bytes()).hexdigest() != record[key]:
            raise RuntimeError(f"Prior verification source changed: {source}")
    if baseline.upstream_source_bindings() != prior["upstream_source_bindings"]:
        raise RuntimeError("The prior verification's upstream source bindings changed")

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = str(HERE)
    env["XDG_CACHE_HOME"] = str(baseline.PROJECT / ".cache-home")
    allowed = set(MODULES) | set(baseline.MODULES)
    records = []
    for name in MODULES:
        source = (HERE / f"{name}.lean").read_text()
        if re.search(r"^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b", source, re.M):
            raise RuntimeError(f"{name}: unproved declaration or placeholder")
        for dependency in re.findall(r"^import\s+(\S+)", source, re.M):
            if not (dependency.startswith("Mathlib.") or dependency in allowed):
                raise RuntimeError(f"{name}: undeclared dependency {dependency}")
        records.append(baseline.run_lean(name, env, audit=False))
        print(f"PASS {name}: source compiled", flush=True)
        records.append(baseline.run_lean(name, env, audit=True))
        print(f"PASS {name}: axiom audit", flush=True)

    result = {
        "scope": "3 general categorical source constructions; no arithmetic APT/IPL/SHE instance, Corollary 3.12, or full IUT build",
        "baseline_verification_sha256": hashlib.sha256(prior_path.read_bytes()).hexdigest(),
        "baseline_sources_unchanged": True,
        "lean_toolchain": prior["lean_toolchain"],
        "records": records,
    }
    (HERE / "critical-path-verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"PASS: {sum(r.get('audited_declarations', 0) for r in records)} declarations audited",
          flush=True)


if __name__ == "__main__":
    main()
