#!/usr/bin/env python3
"""Materialize this exact standalone importing cut; never edit retained owners."""
from pathlib import Path
import argparse,hashlib,json,subprocess,shutil
p=argparse.ArgumentParser();p.add_argument('--repository',required=True,type=Path);p.add_argument('--destination',required=True,type=Path);p.add_argument('--artifact-cache',type=Path);a=p.parse_args()
bundle=Path(__file__).resolve().parent;m=json.loads((bundle/'source-manifest.json').read_text());receipt=json.loads((bundle/'qualified-receipt.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest()
assert not a.destination.exists(),'Choose a fresh isolated destination'
a.destination.mkdir(parents=True)
for x in m['sources']:
 path=x['source'];data=(bundle/'delta'/path).read_bytes() if x['origin']=='delta' else subprocess.run(['git','show',m['base_commit']+':'+path],cwd=a.repository,check=True,capture_output=True).stdout
 assert sha(data)==x['sha256'],path
 dst=a.destination/path;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
for path,h in m['configs'].items():
 data=subprocess.run(['git','show',m['base_commit']+':'+path],cwd=a.repository,check=True,capture_output=True).stdout;assert sha(data)==h,path
 dst=a.destination/path;dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(data)
facets=0
if a.artifact_cache:
 for path,h in m['configs'].items():assert sha((a.artifact_cache/path).read_bytes())==h,path
 for x in receipt['source_records']:
  fs=x['artifacts'];fs={y['path']:y['sha256'] for y in fs} if isinstance(fs,list) else fs
  for path,h in fs.items():
   src=a.artifact_cache/path;assert sha(src.read_bytes())==h,path
   dst=a.destination/path;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(src,dst);facets+=1
 (a.destination/'.lake/packages').symlink_to((a.artifact_cache/'.lake/packages').resolve(),target_is_directory=True)
shutil.copy2(bundle/'PublicationAudit.lean',a.destination/'PublicationAudit.lean')
shutil.copy2(bundle/'ScalarAudit.lean',a.destination/'ScalarAudit.lean')
(a.destination/'materialization.json').write_text(json.dumps({'base_commit':m['base_commit'],'source_count':len(m['sources']),'delta_count':m['delta_count'],'source_configs_all_verified':True,'qualified_cached_artifact_facets_reused':facets,'producer_rebuild_claimed':False,'scope':'Standalone importing cut;NOT default Faltings branch build or intrinsic metric/Haarχ/terminal RR completion'},indent=2)+'\n')
print('Exact standalone cut materialized:',a.destination,';cached facets reused:',facets)
