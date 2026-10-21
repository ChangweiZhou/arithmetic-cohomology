"""Read-only audit of saved compiler records, not a fresh Lean or closure check.

Only current source/log hash-matched successful components count as completed.
Named axiom prints cover only those declarations, not every transitive theorem.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def record_files(here):
    return [here / name for name in (
        'checks.json', 'path-primitive-checks.json', 'level-length-checks.json',
        'bridge-component-checks.json', 'aristotle-conjugacy-check.json',
        'source-assembly-checks.json')
    ] + [here.parent / 'workers/shifts-she/LocalTemperedRationalPoint-check.json']


def latest_records(records):
    latest = {}
    timestamps = {}
    for record in records:
        timestamp = record.get('finished_at', record.get('completed_at'))
        if not timestamp:
            raise ValueError('Compiler record has no completion timestamp: ' + record['module'])
        stamp = datetime.fromisoformat(timestamp.replace('Z', '+00:00'))
        if stamp.tzinfo is None:
            raise ValueError('Record timestamp must include a timezone')
        stamp = stamp.astimezone(timezone.utc)
        module = record['module']
        if module not in timestamps or stamp > timestamps[module]:
            timestamps[module] = stamp
            latest[module] = record
        elif stamp == timestamps[module]:
            # Conflicting simultaneous outcomes must not hide a failure.
            if record.get('exit_code') != 0 or record.get('accepted') is False:
                latest[module] = record
    return latest


def within_root(root, value):
    path = (root / value).resolve()
    if not path.is_relative_to(root.resolve()):
        raise ValueError('Record path escapes repository: ' + str(value))
    return path


def record_log(root, here, record):
    default = str((here / 'logs' / (record['module'] + '.log')).relative_to(root))
    return within_root(root, record.get('log_path', record.get('log', default)))


def axiom_groups(text):
    groups = re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]", text, re.S)
    clean = re.findall(r"'([^']+)' does not depend on any axioms", text)
    return groups, clean


def log_problems(text):
    problems = []
    if re.search(r'declaration uses .sorry.|\bsorryAx\b', text):
        problems.append('sorry in compiler log')
    for name, body in axiom_groups(text)[0]:
        unexpected = {a.strip() for a in body.split(',') if a.strip()} - ALLOWED
        if unexpected:
            problems.append(f'{name}: unexpected axioms {sorted(unexpected)}')
    return problems


def inspect(root=ROOT, here=HERE):
    records = []
    problems = []
    for path in record_files(here):
        if path.exists():
            data = json.loads(path.read_text())
            records.extend(data.get('checks', [data]))
    if not records:
        problems.append('No compiler records were found')
    latest = latest_records(records)
    audited = []
    for module, record in sorted(latest.items()):
        component_problems = []
        if record['exit_code'] != 0 or record.get('accepted') is False:
            source = within_root(root, record['source'])
            changed = source.is_file() and sha(source) != record.get('source_sha256')
            suffix = '; current source differs and is unverified' if changed else ''
            problems.append(f'{module}: latest recorded check failed{suffix}')
            continue
        try:
            source = within_root(root, record['source'])
            log = record_log(root, here, record)
        except ValueError as error:
            problems.append(f'{module}: {error}')
            continue
        for label, path in (('source', source), ('log', log)):
            if not path.is_file() or sha(path) != record.get(label + '_sha256'):
                component_problems.append(f'{label} missing or changed since check')
        if component_problems:
            problems.extend(f'{module}: {p}' for p in component_problems)
            continue
        text = log.read_text()
        component_problems.extend(log_problems(text))
        if component_problems:
            problems.extend(f'{module}: {p}' for p in component_problems)
            continue
        groups, clean = axiom_groups(text)
        audited.append({'module': module, 'printed_axiom_audits': len(groups) + len(clean)})
    return {'scope': 'Saved source/log records only; no fresh Lean or transitive-closure check',
            'records_seen': len(records), 'latest_components': len(latest),
            'completed_components': len(audited),
            'printed_axiom_audits': sum(a['printed_axiom_audits'] for a in audited),
            'problems': problems, 'components': audited}


def main():
    result = inspect()
    print(json.dumps(result, indent=2))
    return bool(result['problems'])


if __name__ == '__main__':
    sys.exit(main())
