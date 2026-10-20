#!/usr/bin/env python3
"""Scoped Gate-F consumer-domain checks. Run only with the coordinator's slot.

Passing targets are reused only when source, olean and audit log all match.
No certificate is emitted until all three fresh targets have passed. Nothing
here verifies the Corollary 3.12 variant, its numerical transfer, E1 or E2.
"""
from pathlib import Path
from datetime import datetime, timezone
import argparse
import json
import os
import re

import verify_arithmetic as v

MODULES = (
    'ActualOriginalCompatibleABCDomain',
    'ActualOriginalCompatibleABCExistence',
    'ActualOriginalCompatibleABCTripod',
)


def record_path(module):
    return v.HERE / 'tmp' / (module + '-export.json')


def checked_record(module):
    path = record_path(module)
    if not path.exists():
        return None
    record = json.loads(path.read_text())
    files = {
        'source_sha256': v.HERE / (module + '.lean'),
        'olean_sha256': v.HERE / (module + '.olean'),
        'log_sha256': v.HERE / (module + '.log'),
    }
    if not all(p.exists() and record.get(k) == v.sha(p) for k, p in files.items()):
        return None
    return record


def audit(module, env):
    source = v.HERE / (module + '.lean')
    clean = v.uncomment(source.read_text())
    if re.search(r'^\s*(?:axiom|opaque)\s|\b(?:sorry|admit)\b', clean, re.M):
        raise RuntimeError('Unproved declaration/placeholder in ' + module)
    record = v.run(module, env)
    names = v.declarations(source.read_text())
    output = (v.HERE / (module + '.log')).read_text()
    found = re.findall(r'depends on axioms:\s*\[([^]]*)\]', output, re.S)
    bad = [a.strip() for ax in found for a in ax.split(',') if a.strip() not in v.ALLOWED]
    count = len(re.findall(r'depends on axioms:|does not depend on any axioms', output))
    if bad or count != len(names):
        raise RuntimeError(f'Audit failed: {bad}; {count}!={len(names)}')
    record.update(
        verified_at=datetime.now(timezone.utc).isoformat(),
        declarations=names,
        audited_declarations=count,
        olean_sha256=v.sha(v.HERE / (module + '.olean')),
        log_sha256=v.sha(v.HERE / (module + '.log')),
    )
    path = record_path(module)
    path.parent.mkdir(exist_ok=True)
    temp = path.with_suffix('.json.tmp')
    temp.write_text(json.dumps(record, indent=2) + '\n')
    temp.replace(path)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--module', action='append', choices=MODULES,
                        help='Only these new targets, in dependency order.')
    parser.add_argument('--compile', action='store_true',
                        help='Launch scoped checks; requires the granted shared compiler slot.')
    args = parser.parse_args()
    selected = set(args.module or MODULES)
    env = os.environ.copy()
    env['LEAN_NUM_THREADS'] = '1'
    paths = (v.HERE, v.HERE.parent / 'descent-ipl', v.HERE.parent / 'shifts-she',
             v.HERE.parent / 'volume-comparison', v.SCOPED)
    env['LEAN_PATH'] = ':'.join(map(str, paths))
    env['XDG_CACHE_HOME'] = str(v.PROJECT / '.cache-home')
    records = []
    for module in MODULES:
        record = checked_record(module)
        if record is None and module in selected and args.compile:
            record = audit(module, env)
            print(f'PASS fresh {module}: {record["audited_declarations"]}', flush=True)
        elif record is not None:
            print(f'REUSE exact checked {module}', flush=True)
        if record is not None:
            records.append(record)
    if len(records) != len(MODULES):
        missing = sorted(set(MODULES) - {r['module'] for r in records})
        print('NO COMPLETE CERTIFICATE; unchecked targets: ' + ', '.join(missing), flush=True)
        return

    seen = {}
    queue = list(MODULES)
    while queue:
        module = queue.pop()
        if module.startswith('Mathlib.') or module in seen:
            continue
        candidates = [root / (module.replace('.', '/') + '.lean')
                      for root in (*paths, v.PROJECT)]
        source = next((p for p in candidates if p.exists()), None)
        if source is None:
            continue
        seen[module] = source
        queue.extend(re.findall(r'^import\s+(\S+)', source.read_text(), re.M))
    bindings = [*seen.values(), v.PROJECT / 'lean-toolchain',
                v.PROJECT / 'lake-manifest.json']
    result = {
        'scope': 'Gate F consumer DOMAIN repair only: variant on scalar-compatible concrete data '
                 'implies classical ABC via actual constructor-based restricted existence, '
                 'closed Tripod providers and genuine anabelian/tempered specialization. '
                 'No proof of the variant, literal3.12-to-variant transfer, E1 or E2.',
        'verified_at': datetime.now(timezone.utc).isoformat(),
        'records': records,
        'audited_declarations': sum(r['audited_declarations'] for r in records),
        'allowed_axioms': sorted(v.ALLOWED),
        'source_bindings': [
            {'path': str(p.relative_to(v.PROJECT)), 'sha256': v.sha(p)}
            for p in sorted(set(bindings))
        ],
        'genuine_headline_premises': [
            'AffOrbicurve.CanLift27.{0}',
            'Variant for every genuine D, LT, TL, QI with ScalarMapCompatibility D',
        ],
        'matching_existence': 'Derived from the actual EllipticCurveData.thetaData choice; '
                              'its carried/canonical scalar equality is proved by rfl '
                              'inside predicate-P existence, not added as an existence premise.',
        'remaining': 'The restricted variant itself, original numerical transfer and E1/E2 remain open. '
                     'A later smaller local-data variant domain would require its own matching '
                     'predicate-P existence coverage; none is inferred here.',
    }
    path = v.HERE / 'original-compatible-abc-verification-result.json'
    temp = path.with_suffix('.json.tmp')
    temp.write_text(json.dumps(result, indent=2) + '\n')
    temp.replace(path)
    print(f'PASS Gate F conditional consumer: {result["audited_declarations"]}; '
          'Corollary3.12 and ABC remain unproved', flush=True)


if __name__ == '__main__':
    main()
