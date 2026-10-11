#!/usr/bin/env python3
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parents[1]
data=json.loads((ROOT/'docs/Parshin/sources/mw_twist_20261011/reconstructed_stream.json').read_text())
lines=['import Mathlib.Tactic','set_option autoImplicit false','set_option maxRecDepth 10000','set_option maxHeartbeats 0','namespace ArithCoh.Parshin.MWTwist','-- Exact finite rational-point certificates; no arithmetic admission follows.']
names=[]
for row in data['rows']:
 u,v,w=row['u'],row['v'],row['w'];name='stream_'+str(row['odd_multiple'])
 names.append(name)
 lines+=['theorem '+name+' :',f'    432*({u}:ℤ)^4-({v}:ℤ)^4=26*({w}:ℤ)^2 ∧',f'    Nat.Coprime {u} {v} ∧ 0<({u}:ℕ) ∧ 0<({v}:ℕ) ∧ 0<({w}:ℕ) := by decide']
lines+=['end ArithCoh.Parshin.MWTwist']
lines+=['#print axioms ArithCoh.Parshin.MWTwist.'+name for name in names]
(ROOT/'RequestProject/Parshin/MWTwist/StreamCertificates.lean').write_text('\n'.join(lines)+'\n')
print('Generated',len(names),'kernel certificates.')
