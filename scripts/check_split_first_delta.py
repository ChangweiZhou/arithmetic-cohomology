#!/usr/bin/env python3
"""All-place exploratory delta estimates; no rigorous quadrature error claimed."""
import sys,json,numpy as np,hashlib
from pathlib import Path

from genus3_theta_delta import delta
root=Path(__file__).resolve().parents[1]/'docs/Parshin/sources/split_first_milestone_20261012'
j=json.loads((root/'archimedean.json').read_text());out=[]
for label,row in [('source',j['source'])]+[(f'z{r["z_label"]}q{r["q_label"]}',r) for r in j['places']]:
 t=np.array(row['tau']);t=t[:,:,0]+1j*t[:,:,1]
 results=[]
 for n in [2048,8192]:
  r=delta(t,n);results.append(r);print(label,n,r['delta_estimate'],r['normalization_spread'],flush=True)
 out.append({'place':label,'runs':results})
 (root/'delta_exploratory.json').write_text(json.dumps({'places':out,'rigorously_bounded':False},indent=2)+'\n')
last=[r['runs'][-1]['delta_estimate'] for r in out]
result={'places':out,'rigorously_bounded':False,
        'source_delta_estimate':last[0],'target_delta_mean_estimate':sum(last[1:])/12,
        'delta_difference_estimate':sum(last[1:])/12-last[0],
        'maximum_two_resolution_change':max(abs(r['runs'][0]['delta_estimate']-r['runs'][1]['delta_estimate']) for r in out),
        'input_sha256':hashlib.sha256((root/'archimedean.json').read_bytes()).hexdigest(),
        'source_sha256':{f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in
                         [Path(__file__),Path(__file__).with_name('genus3_theta_delta.py')]}}
(root/'delta_exploratory.json').write_text(json.dumps(result,indent=2)+'\n')
