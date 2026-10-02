#!/usr/bin/env python3
"""Read existing focused-run evidence only. Does not compile or audit proofs."""
import datetime, hashlib, json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
base=root/'verification/focused-runs'
records=[]
for p in base.glob('*.json'):
    d=json.loads(p.read_text())
    if not d.get('terminal',True):
        records.append({k:d.get(k) for k in ['module','source','heartbeat_at_utc','elapsed_seconds','compiler_slot','log_bytes']})
checked=[]
for p in (base/'receipts').glob('*.json'):
    d=json.loads(p.read_text()); source=root/d['source']
    if d.get('exit_code')==0 and source.exists() and hashlib.sha256(source.read_bytes()).hexdigest()==d['source_sha256']:
        checked.append({'kind':'api_probe' if d['module'].endswith('ApiProbe') else 'proof','module':d['module'],'source':d['source'],'checked_at_utc':d.get('completed_at_utc'),'receipt':str(p.relative_to(root))})
known={x['source'] for x in checked}
pending=[str(p.relative_to(root)) for folder in ['ClosedImmersion','TwistGeneration','PNCohomology','PNTwist'] for p in (root/'RequestProject'/folder).glob('*.lean') if str(p.relative_to(root)) not in known]
print(json.dumps({'observed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'phase':'S3B TP6 complete; Aristotle and coefficient integration','active_focused_checks':records,'current_source_matched_focused_successes':checked,'unchecked_or_changed_sources':pending,'note':'S3A and S3B TP1-TP6 endpoints complete. Finite-projective coefficient comparison remains requested work with Aristotle integration, before final full build and audits.'},indent=2))
