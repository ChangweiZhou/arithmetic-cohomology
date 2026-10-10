#!/usr/bin/env python3
"""Reproducible focused Lean build for the DRR positive degree-one continuation.

Does not declare success from source inspection or cached historical receipts.
Run with the repository's pinned Lean 4.28.0 / Mathlib toolchain in PATH.
The printed standard-axiom lists still require inspecting the saved log.
"""

from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGET = "RequestProject.Archimedean.ComplexFibreIntegratedPositiveOneAudit"
SOURCES = [
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneSpan.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneGram.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneOrthonormal.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneRangeBasis.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneEigenbasis.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneSpectralSums.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedOneZeroEigenspace.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedFullOneHilbertBasis.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedFullOneSpectrum.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedFullOneTraceLedger.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedFullOneOperatorUniqueness.lean",
    "RequestProject/Archimedean/ComplexFibreIntegratedPositiveOneAudit.lean",
]
CONFIGS = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
OUT = ROOT / "verification" / "positive-one-iteration-20261010"
LOG = OUT / "focused-build.log"
RECEIPT = OUT / "receipt.json"
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|implemented_by|unsafe)\b|^\s*axiom\s",
    re.MULTILINE,
)


def utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def digest_all(paths: list[str]) -> dict[str, str]:
    return {rel: sha256(ROOT / rel) for rel in paths}


def uncomment_lean(source: str) -> str:
    """Strip nested Lean block/line comments before scanning proof expressions."""
    out: list[str] = []
    i = 0
    depth = 0
    while i < len(source):
        if source.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and source.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            if source[i] == "\n":
                out.append("\n")
            i += 1
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = len(source) if j < 0 else j
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(out)


def git_head() -> str | None:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        return None


def main() -> int:
    if shutil.which("lake") is None:
        print("BLOCKED: 'lake' is not on PATH; no Lean compilation was performed.", file=sys.stderr)
        return 2
    OUT.mkdir(parents=True, exist_ok=True)
    checked = SOURCES + CONFIGS
    before = digest_all(checked)
    for rel in SOURCES:
        code = uncomment_lean((ROOT / rel).read_text(encoding="utf-8"))
        if FORBIDDEN.search(code):
            print(f"FAILED forbidden proof escape: {rel}", file=sys.stderr)
            return 3

    cmd = ["lake", "build", TARGET]
    started = utc_now()
    head_before = git_head()
    version = subprocess.run(
        ["lake", "env", "lean", "--version"], cwd=ROOT, capture_output=True,
        text=True, check=False,
    )
    with LOG.open("w", encoding="utf-8") as stream:
        completed = subprocess.run(
            cmd, cwd=ROOT, env=os.environ.copy(), text=True,
            stdout=stream, stderr=subprocess.STDOUT, check=False,
        )

    after = digest_all(checked)
    output = LOG.read_text(encoding="utf-8", errors="replace")
    # Kernel check and source consistency are required.  Printing an axiom
    # list is not itself an automated proof that the list contains only
    # standard axioms, so the receipt explicitly separates the two gates.
    passed = (
        completed.returncode == 0
        and "error:" not in output.lower()
        and "panic" not in output.lower()
        and before == after
        and head_before == git_head()
    )
    receipt = {
        "task": TARGET,
        "status": "FOCUSED_LEAN_BUILD_PASSED" if passed else "FOCUSED_LEAN_BUILD_FAILED",
        "started_utc": started,
        "finished_utc": utc_now(),
        "commit_at_start": head_before,
        "commit_at_finish": git_head(),
        "command": cmd,
        "lean_version_stdout": version.stdout.strip(),
        "lean_version_stderr": version.stderr.strip(),
        "lean_version_exit_code": version.returncode,
        "lean_exit_code": completed.returncode,
        "source_and_config_unchanged": before == after,
        "source_and_config_sha256": before,
        "diagnostic_log": str(LOG.relative_to(ROOT)),
        "logical_dependency_review": "MANUAL_INSPECTION_REQUIRED",
        "limits": [
            "No complete DRR, GAGA, Mumford normalization or Quillen comparison is claimed.",
            "ConstructedSpectralMetricCandidate.lean is an independent uncompiled modeled-line candidate, not part of this spectral audit.",
            "A focused build is not a full repository acceptance test.",
            "The accompanying #print axioms messages must be inspected for standard axioms.",
        ],
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"{receipt['status']}: {RECEIPT.relative_to(ROOT)}")
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
