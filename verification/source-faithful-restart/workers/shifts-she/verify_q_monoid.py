#!/usr/bin/env python3
"""Verify the actual local q-monoid, full unit action and native mu marking."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
DIAGRAM = "--diagram" in sys.argv
MU_FROB = "--mu-frobenioid" in sys.argv
Q_FROB = "--q-frobenioid" in sys.argv
Q_SPLIT = "--fixed-q-split" in sys.argv
Q_FUNCTOR = "--marked-q-functor" in sys.argv
MODULE = ("ActualMarkedQFunctor" if Q_FUNCTOR else
          "ActualFixedStageQMonoid" if Q_SPLIT else
          "ActualQFrobenioidMarking" if Q_FROB else
          "ActualGaloisMuFrobenioid" if MU_FROB else
          "ActualQMarkingDiagram" if DIAGRAM else "ActualNativeQMonoid")
SOURCE = HERE / (MODULE + ".lean")
AUDIT = HERE / ("MarkedQFunctorAudit.lean" if Q_FUNCTOR else
                "FixedStageQAudit.lean" if Q_SPLIT else
                "QFrobenioidAudit.lean" if Q_FROB else
                "MuFrobenioidAudit.lean" if MU_FROB else
                "QMarkingAudit.lean" if DIAGRAM else "QMonoidAudit.lean")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def run(path, output=None):
    env = dict(os.environ, LEAN_NUM_THREADS="2",
               LEAN_PATH=os.pathsep.join([str(HERE), str(HERE.parent / "descent-ipl"),
                                         str(HERE.parent / "hull-quotient"),
                                         str(HERE.parent / "volume-comparison"),
                                         str(HERE.parents[1])]),
               XDG_CACHE_HOME=str(ROOT / ".cache-home"))
    cmd = ["lake", "env", "lean", "--root=" + str(HERE),
           "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(path)]
    if output:
        cmd += ["-o", str(output)]
    r = subprocess.run(cmd, cwd=ROOT, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
    path.with_suffix(".log").write_text(r.stdout)
    if r.returncode:
        raise RuntimeError(r.stdout)
    return r.stdout


def main():
    source = SOURCE.read_text()
    names = re.findall(r"^(?:@\[[^\n]+\]\s*)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)",
                       source, re.M)
    if re.search(r"^\s*(?:axiom|opaque|sorry|admit)\b", source, re.M):
        raise RuntimeError("Unverified declaration/proof token")
    prefix = "Iut.SourceFaithful." + MODULE + "."
    AUDIT.write_text("import " + MODULE + "\n\n" +
                     "\n".join("#print axioms " + prefix + n for n in names) + "\n")
    if "--audit-only" not in sys.argv:
        run(SOURCE, SOURCE.with_suffix(".olean"))
    log = run(AUDIT)
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    matches += [(name, "") for name in
                re.findall(r"'([^']+)' does not depend on any axioms", log)]
    if len(matches) != len(names):
        raise RuntimeError("Incomplete axiom audit")
    axioms = {}
    for name, raw in matches:
        used = {x.strip() for x in raw.split(",") if x.strip()}
        if not used <= STANDARD:
            raise RuntimeError(f"Unexpected axioms: {name}: {used - STANDARD}")
        axioms[name] = sorted(used)
    result = {
        "all_passed": True, "declarations": len(names),
        "verified_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "scope": ("Actual root-orbit q-marked local Frobenioid functors/natural square and marked covers of every original orbit" if Q_FUNCTOR else
                  "Actual fixed-prequotient stage split q monoid and own-stage mu transport" if Q_SPLIT else
                  "Actual normalized q marking inside local Galois/mu Frobenioids and realification" if Q_FROB else
                  "Actual objectwise prequotient-invariant mu local Frobenioid" if MU_FROB else
                  "Actual all-embedding finite-field marked diagram" if DIAGRAM else
                  "Actual closure q-monoid/Galois/mu marking") +
                 "; no log-link or global cQ3/SHE claim",
        "source_sha256": digest(SOURCE), "audit_sha256": digest(AUDIT), "axioms": axioms,
        "source_bindings": {
            "verification/source-faithful-restart/ActualGaloisUnits.lean":
                digest(ROOT / "verification/source-faithful-restart/ActualGaloisUnits.lean"),
            ".lake/packages/mathlib/Mathlib/NumberTheory/Padics/Complex.lean":
                digest(ROOT / ".lake/packages/mathlib/Mathlib/NumberTheory/Padics/Complex.lean"),
        },
    }
    if DIAGRAM:
        extra = [HERE / "ActualNativeQMonoid.lean",
                 HERE.parent / "descent-ipl/ActualLocalEmbeddingSystem.lean",
                 HERE.parents[1] / "ActualLocalUnitSystem.lean"]
        result["source_bindings"].update({str(p.relative_to(ROOT)): digest(p) for p in extra})
    if MU_FROB:
        extra = [HERE.parent / ("descent-ipl/" + n + ".lean") for n in
                 ["ActualPAdicGaloisFrobenioid", "ActualGaloisFrobenioidModel",
                  "SourceFrobenioidModel", "SourceFrobenioidModelFrobenioid",
                  "SourceFrobenioidOrbitBase"]]
        extra += [HERE.parent / ("hull-quotient/" + n + ".lean") for n in
                  ["SourceFrobenioidBasic", "SourceFrobenioidDefs"]]
        result["source_bindings"].update({str(p.relative_to(ROOT)): digest(p) for p in extra})
    if Q_FROB or Q_SPLIT or Q_FUNCTOR:
        extra = [HERE / (n + ".lean") for n in
                 ["ActualGaloisMuFrobenioid", "ActualQMarkingDiagram", "ActualNativeQMonoid"]]
        extra += [HERE.parent / ("descent-ipl/" + n + ".lean") for n in
                  ["ActualLocalFieldRealization", "ActualPAdicGaloisFrobenioid",
                   "ActualGaloisFrobenioidModel", "SourceFrobenioidModel",
                   "ActualLocalEmbeddingSystem"]]
        extra += [HERE.parent / ("volume-comparison/" + n + ".lean") for n in
                  ["ActualLocalRealification", "ActualLocalMuRealification",
                   "ActualLocalPrincipalSpan"]]
        if Q_SPLIT or Q_FUNCTOR:
            extra += [HERE / "ActualQFrobenioidMarking.lean"]
        result["source_bindings"].update({str(p.relative_to(ROOT)): digest(p) for p in extra})
    output = ("marked-q-functor-verification-result.json" if Q_FUNCTOR else
              "fixed-stage-q-verification-result.json" if Q_SPLIT else
              "q-frobenioid-verification-result.json" if Q_FROB else
              "mu-frobenioid-verification-result.json" if MU_FROB else
              "q-marking-verification-result.json" if DIAGRAM else "q-monoid-verification-result.json")
    (HERE / output).write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"all_passed": True, "declarations": len(names)}))


if __name__ == "__main__":
    main()
