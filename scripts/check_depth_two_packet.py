from pathlib import Path
import json,hashlib,runpy,time
src=Path(__file__).resolve().parents[1]/'docs/Parshin/sources/depth_two_packet_20261016'
manifest=json.loads((src/'MANIFEST.json').read_text())
for n,h in manifest.items():assert hashlib.sha256((src/n).read_bytes()).hexdigest()==h,n
before=(src/'results.json').read_bytes()
start=time.monotonic();ns=runpy.run_path(str(src/'check_packet.py'))
assert (src/'results.json').read_bytes()==before
import numpy as np
B=ns['B'];base=ns['base_id'];U=ns['U'];packet=set(map(int,ns['packet']))
# Independently screen the intrinsic packet by all 64 actual kernel vectors.
cs=np.array(list(__import__('itertools').product(range(4),repeat=3)),dtype=int)
points=np.einsum('ab,nbc->nac',cs,B)%4
insideW=(points[:,:,1]==0)&(points[:,:,3]==2*points[:,:,0]%4)
primitiveTail=(points[:,:,4]%2!=0)|(points[:,:,5]%2!=0)
short=(ns['u_count']==2)&~np.any(insideW&primitiveTail,axis=1)
assert set(map(int,np.flatnonzero(short)))==packet
out={'bases':B.tolist(),'pivots':ns['piv'].tolist(),'binary_bases':[a.tolist()for a,p in ns['bases']],'binary_pivots':[list(p)for a,p in ns['bases']],'packet':sorted(packet),'first':base.tolist(),'permutation':ns['perm'],'planes':np.array(ns['planes']).tolist()}
(src/'CERTIFICATE_DATA.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
(src/'REPRODUCTION.json').write_text(json.dumps({'seconds':time.monotonic()-start,'assertion_groups':len(ns['checks']),'results_byte_identical':True,'intrinsic_short_test_matches_packet':True,'numpy':np.__version__,'sympy':ns['sp'].__version__},indent=2)+'\n')
print('INDEPENDENT SHORT CRITERION MATCHES',len(packet))
