#!/usr/bin/env python3
"""Recompile the bounded arithmetic substep and audit every named declaration."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SOURCE = HERE / "ActualHolomorphicUnitAbsorption.lean"
AUDIT = HERE / "Audit.lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(path, output=None):
    env = dict(os.environ, LEAN_NUM_THREADS="2", LEAN_PATH=str(HERE),
               XDG_CACHE_HOME=str(ROOT / ".cache-home"))
    args = ["lake", "env", "lean", "--root=" + str(HERE),
            "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(path)]
    if output:
        args.extend(["-o", str(output)])
    result = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, timeout=900)
    path.with_suffix(".log").write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def write_audit():
    source = SOURCE.read_text()
    names = re.findall(
        r"^(?:@\[[^\n]+\]\s*)?(?:abbrev|def|theorem|lemma)\s+(\w+)",
        source, re.M)
    if re.search(r"^\s*(?:axiom|opaque|sorry|admit)\b", source, re.M):
        raise RuntimeError("Unverified declaration/proof token")
    prefix = "Iut.SourceFaithful.ActualHolomorphicUnitAbsorption."
    AUDIT.write_text("import ActualHolomorphicUnitAbsorption\n\n" +
                     "\n".join("#print axioms " + prefix + n for n in names) + "\n")
    return names


def record(names, audit_text):
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", audit_text)
    if len(matches) != len(names):
        raise RuntimeError("Incomplete axiom audit")
    axioms = {}
    for name, raw in matches:
        used = {x.strip() for x in raw.split(",") if x.strip()}
        if not used <= STANDARD:
            raise RuntimeError(f"Unexpected axioms for {name}: {used - STANDARD}")
        axioms[name] = sorted(used)
    bindings = [ROOT / "Iut/Concrete/LocalConstruct" / (n + ".lean") for n in
                ["Packet", "Integral", "MaximalOrder", "ResidueField", "Haar",
                 "Volume", "Admissible", "Hull"]]
    result = {
        "scope": "Actual nonarchimedean unit absorption; no full IUT arrow or ABC claim",
        "verified_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "declarations": len(names), "source_sha256": digest(SOURCE),
        "audit_sha256": digest(AUDIT), "axioms": axioms,
        "source_bindings": {str(p.relative_to(ROOT)): digest(p) for p in bindings},
        "all_passed": True,
    }
    (HERE / "verification-result.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    names = write_audit()
    run(SOURCE, SOURCE.with_suffix(".olean"))
    result = record(names, run(AUDIT))
    print(json.dumps({"all_passed": True, "declarations": result["declarations"]}))
