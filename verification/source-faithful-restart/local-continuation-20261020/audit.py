"""Read-only audit of this local session's completed compiler records.

Does not compile or change artifacts. A passing source/log hash is evidence for
that recorded component only, never for Stage 1 or all transitive sources.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    records = []
    for name in ('checks.json', 'path-primitive-checks.json', 'level-length-checks.json', 'bridge-component-checks.json'):
        path = HERE / name
        if path.exists():
            records.extend(json.loads(path.read_text())['checks'])
    path = HERE.parent / 'workers/shifts-she/LocalTemperedRationalPoint-check.json'
    if path.exists():
        records.append(json.loads(path.read_text()))
    latest = {record['module']: record for record in records}
    problems = []
    audited = []
    for module, record in sorted(latest.items()):
        if record['exit_code'] != 0:
            problems.append(f'{module}: latest recorded check failed')
            continue
        source = ROOT / record['source']
        log = ROOT / record.get('log_path', record.get('log', str((HERE / 'logs' / (module + '.log')).relative_to(ROOT))))
        for label, path in (('source', source), ('log', log)):
            if not path.exists() or sha(path) != record[label + '_sha256']:
                problems.append(f'{module}: {label} missing or changed since check')
        if not log.exists():
            continue
        text = log.read_text()
        if re.search(r'declaration uses .sorry.|\bsorryAx\b', text):
            problems.append(f'{module}: sorry in compiler log')
        groups = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.S)
        clean = re.findall(r"'([^']+)' does not depend on any axioms", text)
        for name, body in groups:
            axioms = {a.strip() for a in body.split(',') if a.strip()}
            if axioms - ALLOWED:
                problems.append(f'{module}: {name}: unexpected axioms {sorted(axioms - ALLOWED)}')
        audited.append({'module': module, 'printed_axiom_audits': len(groups) + len(clean)})
    print(json.dumps({'completed_components': len(audited),
                      'printed_axiom_audits': sum(a['printed_axiom_audits'] for a in audited),
                      'problems': problems, 'components': audited}, indent=2))
    return bool(problems)


if __name__ == '__main__':
    sys.exit(main())
