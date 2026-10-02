#!/usr/bin/env python3
"""Read existing S4 focused-run evidence only. Does not compile or audit proofs."""
import datetime, hashlib, json
from pathlib import Path
root = Path(__file__).resolve().parents[1]
base = root / 'verification/focused-runs'
prefix = 'RequestProject.ProjectiveFiniteness.'
now = datetime.datetime.now(datetime.timezone.utc)
latest = {}
for p in sorted(base.glob('*.json')):
    d = json.loads(p.read_text())
    if d.get('module', '').startswith(prefix):
        m = d['module']
        if m not in latest or d.get('started_at_utc', '') > latest[m].get('started_at_utc', ''):
            latest[m] = d
active = []
for d in latest.values():
    if not d.get('terminal', True):
        row = {k: d.get(k) for k in ['module', 'source', 'heartbeat_at_utc',
                                     'elapsed_seconds', 'compiler_slot', 'log_bytes']}
        hb = datetime.datetime.fromisoformat(d['heartbeat_at_utc'])
        row['heartbeat_recent'] = (now - hb).total_seconds() < 180
        active.append(row)
checked = []
for p in sorted((base / 'receipts').glob('*.json')):
    d = json.loads(p.read_text())
    if not d.get('module', '').startswith(prefix):
        continue
    source = root / d['source']
    if (d.get('exit_code') == 0 and source.exists()
            and hashlib.sha256(source.read_bytes()).hexdigest() == d['source_sha256']):
        checked.append({'module': d['module'], 'source': d['source'],
                        'checked_at_utc': d.get('completed_at_utc'),
                        'receipt': str(p.relative_to(root))})
known = {x['source'] for x in checked}
pending = [str(p.relative_to(root))
           for p in sorted((root / 'RequestProject/ProjectiveFiniteness').glob('*.lean'))
           if str(p.relative_to(root)) not in known]
progress = json.loads((root / '.verification/proof-progress.json').read_text())
print(json.dumps({'observed_at_utc': now.isoformat(), 'phase': progress['phase'],
                  'recorded_progress': progress, 'active_focused_checks': active,
                  'current_source_matched_focused_successes': checked,
                  'unchecked_or_changed_s4_sources': pending,
                  'note': 'Read-only status from existing S4 receipts and heartbeat records. '
                          'Focused success is not full S4 acceptance. The copied S3 acceptance '
                          'belongs only to the accepted PR7 base.'}, indent=2))
