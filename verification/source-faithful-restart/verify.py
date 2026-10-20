#!/usr/bin/env python3
"""Compile the explicitly scoped source constructions and audit their axioms.

Run from any directory. This is not the full upstream IUT build.
"""

from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent.parent
MODULES = (
    "ActualGaloisUnits",
    "SourcePolymorphisms",
    "SourceCategoryIsomorphisms",
    "ActualLocalUnitSystem",
    "ActualLocalIsometries",
    "ActualArchimedeanUnits",
    "UnramifiedQuadraticCover",
    "QuadraticCoverCharts",
    "QuadraticCoverFibres",
    "ActualWeierstrassCover",
    "WeierstrassTwoTorsionNormalization",
    "ActualTwoTorsionCover",
    "ActualTateQuotientMaps",
    "ActualTateQuotientKernels",
    "ActualTateCurveMaps",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
UPSTREAM_IMPORTS = {
    "TateCurvesTheta.TateCurve.Quotient",
    "TateCurvesTheta.TateCurve.TateUniformization",
    "TateCurvesTheta.TateCurve.TatePointOnCurve",
}


def run_lean(name: str, env: dict[str, str], *, audit: bool) -> dict:
    module = name + ("Audit" if audit else "")
    source = HERE / f"{module}.lean"
    log = HERE / f"{module}.log"
    command = [
        "lake", "env", "lean", f"--root={HERE}",
        "-DrelaxedAutoImplicit=false", "-Dwarn.sorry=true", str(source),
    ]
    if not audit:
        command += ["-o", str(HERE / f"{module}.olean")]
    result = subprocess.run(
        command, cwd=PROJECT, env=env, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    log.write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"{module}: Lean exit {result.returncode}; see {log}")
    if re.search(r"\bsorryAx\b|declaration uses 'sorry'", result.stdout):
        raise RuntimeError(f"{module}: unproved placeholder in {log}")
    record = {"module": module, "exit_code": 0, "log": log.name}
    if audit:
        groups = re.findall(r"depends on axioms:\s*\[([^]]*)\]", result.stdout)
        axioms = {x.strip() for group in groups for x in group.split(",") if x.strip()}
        unexpected = axioms - STANDARD_AXIOMS
        if unexpected:
            raise RuntimeError(f"{module}: unexpected axioms {sorted(unexpected)}")
        requested = len(re.findall(r"^#print axioms\s", source.read_text(), re.M))
        reported = len(re.findall(
            r"(?:depends on axioms:|does not depend on any axioms)", result.stdout
        ))
        if requested != reported or requested == 0:
            raise RuntimeError(f"{module}: expected {requested} audit entries, got {reported}")
        record.update(audited_declarations=reported, axioms=sorted(axioms))
    else:
        record["source_sha256"] = hashlib.sha256(source.read_bytes()).hexdigest()
    return record


def run_combined_audits(env: dict[str, str]) -> list[dict]:
    """Load the large Tate dependencies once for all declaration audits."""
    lines = [f"import {name}" for name in MODULES]
    for name in MODULES:
        source = (HERE / f"{name}Audit.lean").read_text()
        if re.findall(r"^import\s+(\S+)", source, re.M) != [name]:
            raise RuntimeError(f"{name}Audit: unexpected imports")
        declarations = re.findall(r"^#print axioms\s+(\S+)", source, re.M)
        if not declarations:
            raise RuntimeError(f"{name}Audit: empty declaration audit")
        lines += ["section", f'#eval IO.println "BEGIN_IUT_AUDIT_{name}"']
        lines += [re.sub(r"^import\s+\S+\s*$", "", source, flags=re.M)]
        lines += [f'#eval IO.println "END_IUT_AUDIT_{name}"', "end"]
    source = HERE / "CombinedAudit.lean"
    source.write_text("\n".join(lines) + "\n")
    result = subprocess.run(
        ["lake", "env", "lean", f"--root={HERE}", "-DrelaxedAutoImplicit=false",
         "-Dwarn.sorry=true", str(source)],
        cwd=PROJECT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (HERE / "CombinedAudit.log").write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"CombinedAudit: Lean exit {result.returncode}; see CombinedAudit.log")
    if re.search(r"\bsorryAx\b|declaration uses 'sorry'", result.stdout):
        raise RuntimeError("CombinedAudit: unproved placeholder")
    records = []
    for name in MODULES:
        begin, end = f"BEGIN_IUT_AUDIT_{name}\n", f"END_IUT_AUDIT_{name}\n"
        if result.stdout.count(begin) != 1 or result.stdout.count(end) != 1:
            raise RuntimeError(f"{name}Audit: missing or duplicate audit boundary")
        body = result.stdout.split(begin, 1)[1].split(end, 1)[0]
        log = HERE / f"{name}Audit.log"
        log.write_text(body)
        groups = re.findall(r"depends on axioms:\s*\[([^]]*)\]", body)
        axioms = {x.strip() for group in groups for x in group.split(",") if x.strip()}
        if axioms - STANDARD_AXIOMS:
            raise RuntimeError(f"{name}Audit: unexpected axioms {sorted(axioms - STANDARD_AXIOMS)}")
        audit_source = HERE / f"{name}Audit.lean"
        requested = len(re.findall(r"^#print axioms\s", audit_source.read_text(), re.M))
        reported = len(re.findall(r"(?:depends on axioms:|does not depend on any axioms)", body))
        if requested != reported:
            raise RuntimeError(f"{name}Audit: expected {requested} entries, got {reported}")
        records.append({
            "module": name + "Audit", "exit_code": 0, "log": log.name,
            "audited_declarations": reported, "axioms": sorted(axioms),
            "audit_source_sha256": hashlib.sha256(audit_source.read_bytes()).hexdigest(),
        })
    return records


def main() -> None:
    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = "2"
    env["LEAN_PATH"] = str(HERE)
    env["XDG_CACHE_HOME"] = str(PROJECT / ".cache-home")
    bindings = upstream_source_bindings()
    sources = []
    for name in MODULES:
        text = (HERE / f"{name}.lean").read_text()
        if re.search(r"^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b", text, re.M):
            raise RuntimeError(f"{name}: unproved declaration or placeholder in source")
        for dependency in re.findall(r"^import\s+(\S+)", text, re.M):
            if not (dependency.startswith("Mathlib.") or dependency in MODULES
                    or dependency in UPSTREAM_IMPORTS):
                raise RuntimeError(f"{name}: dependency outside the declared scope: {dependency}")
        sources.append(run_lean(name, env, audit=False))
        print(f"PASS {name}: source compiled", flush=True)
    audits = run_combined_audits(env)
    records = [record for pair in zip(sources, audits) for record in pair]
    print(f"PASS combined axiom audit: {sum(r['audited_declarations'] for r in audits)} declarations",
          flush=True)
    summary = {
        "scope": f"{len(MODULES)} source-construction components; not Corollary 3.12 or a full IUT build",
        "lean_toolchain": (PROJECT / "lean-toolchain").read_text().strip(),
        "upstream_source_bindings": bindings,
        "records": records,
    }
    (HERE / "verification-result.json").write_text(json.dumps(summary, indent=2) + "\n")


def upstream_source_bindings() -> dict:
    manifest = json.loads((PROJECT / "lake-manifest.json").read_text())
    package = next(p for p in manifest["packages"] if p["name"] == "«tate-curves-theta»")
    package_root = PROJECT / ".lake/packages/tate-curves-theta"
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=package_root, text=True,
    ).strip()
    if revision != package["rev"]:
        raise RuntimeError("Tate dependency differs from the pinned manifest revision")
    sources = {}
    for module in sorted(UPSTREAM_IMPORTS):
        relative = module.replace(".", "/") + ".lean"
        sources[relative] = hashlib.sha256((package_root / relative).read_bytes()).hexdigest()
    return {"package": package["url"], "revision": revision, "source_sha256": sources}


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError) as error:
        print(f"FAIL: {error}", file=sys.stderr)
        sys.exit(1)
