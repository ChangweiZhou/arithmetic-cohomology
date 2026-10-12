#!/usr/bin/env python3
"""Fail-fast CP2 Lean proof-chain verifier; never certify a dry-run.

Run in the repository checkout with Lean 4.28/mathlib dependencies preinstalled.
Does not contact GitHub, change branches, or start CI. Each process is bounded
(default 300 seconds). The first failed module stops the chain.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import shutil
import subprocess
import sys
import time

NODAL = [
    'RequestProject.Mumford.NodeCotangentDefect',
    'RequestProject.Mumford.NodeChartUnit',
    'RequestProject.Mumford.NodeChartCotangentNaturality',
    'RequestProject.Mumford.NodeChartKaehlerPullback',
    'RequestProject.Mumford.NodeBranchSwap',
    'RequestProject.Mumford.NodeIntrinsicConormalSwap',
    'RequestProject.Mumford.NodeIntrinsicAdjunctionDual',
    'RequestProject.Mumford.NodeIntrinsicUnitAdjunction',
    'RequestProject.Mumford.NodeMixedUnitSwap',
    'RequestProject.Mumford.NodeTwoUnitComposition',
]
PLANE = [
    'RequestProject.Mumford.PrincipalConormalUnit',
    'RequestProject.Mumford.PrincipalConormalNormalDualUnit',
    'RequestProject.Mumford.PlaneEquationUnitAdjunction',
    'RequestProject.Mumford.PlanePresentationUnitComparison',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTransport',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTensor',
    'RequestProject.Mumford.PlaneSeparateAdjunctionTensorEquiv',
]

TORSION = [
    'RequestProject.DRR.Noether.TorsionQuotientDeterminant',
    'RequestProject.DRR.Noether.TorsionNodeDeterminant',
    'RequestProject.DRR.Noether.TorsionIntegralDeterminantLine',
    'RequestProject.DRR.Noether.ThickNodeCotangentDeterminant',
    'RequestProject.DRR.Noether.NodeDiscriminantLine',
    'RequestProject.DRR.Noether.CotangentBoundaryDiscriminant',
]
AUDIT_OVERRIDE = {
    'RequestProject.Mumford.NodeCotangentDefect':
        'RequestProject.Mumford.NodeDefectAudit',
    'RequestProject.DRR.Noether.CotangentBoundaryDiscriminant':
        'RequestProject.DRR.Noether.NodeDiscriminantAudit',
}
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+([^\n]+)$', re.M)
FORBIDDEN = re.compile(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by|axiom)\b|debug\.skipKernelTC')


def mask_comments_and_strings(src: str) -> str:
    """Hide Lean nested block comments, line comments and string literals."""
    chars = list(src)
    i = depth = 0

    def mask(start: int, end: int) -> None:
        for j in range(start, end):
            if chars[j] != '\n':
                chars[j] = ' '

    while i < len(src):
        if depth:
            if src.startswith('/-', i):
                mask(i, i + 2); i += 2; depth += 1
            elif src.startswith('-/', i):
                mask(i, i + 2); i += 2; depth -= 1
            else:
                mask(i, i + 1); i += 1
        elif src.startswith('/-', i):
            mask(i, i + 2); i += 2; depth = 1
        elif src.startswith('--', i):
            end = src.find('\n', i)
            if end < 0: end = len(src)
            mask(i, end); i = end
        elif src[i] == '"':
            start = i; i += 1
            while i < len(src):
                if src[i] == '\\':
                    i += 2
                elif src[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            mask(start, i)
        else:
            i += 1
    if depth:
        raise ValueError('unterminated Lean block comment')
    return ''.join(chars)


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_path(root: Path, module: str) -> Path:
    return root / (module.replace('.', '/') + '.lean')


def closure(root: Path, targets: list[str]) -> dict[str, Path]:
    pending = list(targets)
    found: dict[str, Path] = {}
    while pending:
        module = pending.pop()
        if module in found:
            continue
        file = source_path(root, module)
        if not file.is_file():
            raise FileNotFoundError(f'{module}: missing {file}')
        content = mask_comments_and_strings(file.read_text())
        escaped = FORBIDDEN.search(content)
        if escaped:
            line = content.count('\n', 0, escaped.start()) + 1
            raise ValueError(f'proof escape {escaped.group()} at {module}:{line}')
        found[module] = file
        for clause in IMPORT.findall(content):
            for child in clause.split():
                if child.startswith('RequestProject.'):
                    pending.append(child)
    return found


def run(cmd: list[str], root: Path, log: Path, seconds: int) -> dict:
    env = {**os.environ, 'LEAN_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1',
           'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}
    began = time.monotonic()
    with log.open('w') as stream:
        process = subprocess.Popen(cmd, cwd=root, env=env, stdout=stream,
                                   stderr=subprocess.STDOUT, start_new_session=True)
        try:
            code = process.wait(timeout=seconds)
            return {'exit_code': code, 'timed_out': False,
                    'elapsed_seconds': round(time.monotonic() - began, 3)}
        except subprocess.TimeoutExpired:
            # Kill all child Lean processes as well as Lake; a five-minute
            # budget must not leak orphan workers after the parent exits.
            os.killpg(process.pid, signal.SIGKILL)
            process.wait()
            return {'exit_code': None, 'timed_out': True,
                    'elapsed_seconds': round(time.monotonic() - began, 3)}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    ap.add_argument('--family', choices=('nodal', 'plane', 'torsion', 'both', 'all'), default='nodal')
    ap.add_argument('--stage', action='append', default=[], help='Explicit module(s) instead of a family')
    ap.add_argument('--timeout', type=int, default=300, help='Hard bound in seconds PER process (max 300)')
    ap.add_argument('--dry-run', action='store_true', help='Validate closure/plan, do NOT compile')
    ap.add_argument('--no-audits', action='store_true')
    args = ap.parse_args(argv)
    if not 0 < args.timeout <= 300:
        ap.error('--timeout must be between 1 and 300 seconds')
    root = args.root.resolve()
    family_stages = {
        'nodal': NODAL,
        'plane': PLANE,
        'torsion': TORSION,
        'both': NODAL + TORSION,
        'all': NODAL + PLANE + TORSION,
    }
    stages = args.stage or family_stages[args.family]
    requested_audits = {
        m: AUDIT_OVERRIDE.get(m, m + 'Audit') for m in stages
    }
    audits = {m: module for m, module in requested_audits.items()
              if not args.no_audits and source_path(root, module).is_file()}
    try:
        files = closure(root, stages + list(audits.values()))
    except (OSError, ValueError) as exc:
        print(json.dumps({'passed': False, 'phase': 'source_gate', 'error': str(exc)}))
        return 2
    hashes = {m: sha(path) for m, path in files.items()}
    config = {name: sha(root / name) for name in ['lean-toolchain', 'lake-manifest.json']
              if (root / name).is_file()}
    plan = {'family': args.family, 'stages': stages, 'available_audits': audits,
            'missing_audits': [m for m in stages if m not in audits and not args.no_audits],
            'source_files': len(files), 'source_hashes': hashes,
            'config_hashes': config, 'dry_run': args.dry_run, 'kernel_verified': False}
    if args.dry_run:
        print(json.dumps({'passed': False, 'phase': 'plan_only', **plan}, indent=2))
        return 0
    if not config.get('lean-toolchain') or not config.get('lake-manifest.json'):
        print(json.dumps({'passed': False, 'phase': 'preflight', 'error': 'missing Lean pin/manifest'}))
        return 2
    lake = shutil.which('lake'); lean = shutil.which('lean')
    if not lake or not lean:
        print(json.dumps({'passed': False, 'phase': 'preflight', 'error': 'Lean/Lake unavailable',
                          'planned_stages': stages}))
        return 2
    pin = (root / 'lean-toolchain').read_text().strip().rsplit(':', 1)[-1]
    reported_version = subprocess.check_output([lean, '--version'], text=True).strip()
    if not re.search(r'\bversion\s+' + re.escape(pin.removeprefix('v')) + r'\b', reported_version):
        print(json.dumps({'passed': False, 'phase': 'preflight',
                          'error': 'Lean version does not match pinned toolchain',
                          'pin': pin, 'installed': reported_version}))
        return 2
    logroot = root / '.verification' / 'cp2-local'
    logroot.mkdir(parents=True, exist_ok=True)
    record = {**plan, 'started_utc': dt.datetime.now(dt.timezone.utc).isoformat(),
              'lean_version': reported_version,
              'stage_results': [], 'fully_audited': False}
    receipt = logroot / 'receipt.json'

    def save() -> None:
        record['ended_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
        record['kernel_verified'] = False
        receipt.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')

    for mod in stages:
        if any(sha(file) != hashes[m] for m, file in files.items()):
            record['failure'] = 'source changed during verification'; save(); return 1
        tag = mod.replace('.', '_')
        logfile = logroot / (tag + '.log')
        command = [lake, 'build', mod]
        outcome = run(command, root, logfile, args.timeout)
        line = {'module': mod, 'build': outcome, 'build_log': str(logfile.relative_to(root)),
                'source_sha256': hashes[mod]}
        record['stage_results'].append(line)
        if outcome['exit_code'] != 0 or outcome['timed_out']:
            record['failure'] = f'first failed module: {mod}'
            save()
            print(json.dumps({'passed': False, 'failure': record['failure'],
                              'build': outcome, 'log_tail': logfile.read_text()[-2600:]}, indent=2))
            return 1
        audit = audits.get(mod)
        if audit:
            alog = logroot / (tag + '_axioms.log')
            ao = run([lake, 'env', 'lean', str(source_path(root, audit).relative_to(root))],
                     root, alog, args.timeout)
            line['audit'] = ao
            if ao['exit_code'] != 0 or ao['timed_out']:
                record['failure'] = f'axiom audit failed to execute: {audit}'
                save(); return 1
            # Delegate receipt parsing to the existing repo checker, avoid duplicating it.
            checker = root / 'scripts' / 'check_axioms.py'
            if checker.is_file():
                co = run([sys.executable, str(checker),
                          str(source_path(root, audit)), str(alog)],
                         root, logroot / (tag + '_axiom_check.json'), args.timeout)
                line['axiom_receipt_check'] = co
                if co['exit_code'] != 0 or co['timed_out']:
                    record['failure'] = f'axiom receipt invalid: {audit}'
                    save(); return 1
            else:
                record['failure'] = 'missing existing scripts/check_axioms.py'
                save(); return 1
        save()
    if any(sha(file) != hashes[m] for m, file in files.items()) or any(
            sha(root / key) != value for key, value in config.items()):
        record['failure'] = 'source/config changed after verification'; save(); return 1
    record['kernel_verified'] = True
    record['fully_audited'] = len(audits) == len(stages) and not args.no_audits
    record['passed'] = record['kernel_verified'] and record['fully_audited']
    record['ended_utc'] = dt.datetime.now(dt.timezone.utc).isoformat()
    receipt.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'kernel_verified': record['kernel_verified'],
                      'fully_audited': record['fully_audited'],
                      'passed': record['passed'], 'receipt': str(receipt)}))
    return 0 if record['passed'] or args.no_audits else 1

if __name__ == '__main__':
    raise SystemExit(main())
