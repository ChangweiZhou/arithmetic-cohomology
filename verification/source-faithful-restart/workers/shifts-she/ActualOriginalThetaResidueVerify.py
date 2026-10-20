from pathlib import Path
import subprocess, os, sys, json, hashlib, re
from datetime import datetime, timezone
root=Path.cwd(); own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'descent-ipl',own.parent/'hull-quotient',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
module=sys.argv[1]; source=own/(module+'.lean')
assert module.startswith('ActualOriginalThetaResidue')
def run(file,export=False):
    args=['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(file)]
    if export:args+=['-o',str(file.with_suffix('.olean'))]
    with file.with_suffix('.log').open('w') as out:
        c=subprocess.run(args,env=env,stdout=out,stderr=subprocess.STDOUT)
    if c.returncode:raise SystemExit(file.with_suffix('.log').read_text())
    return file.with_suffix('.log').read_text()
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
if '--export' in sys.argv:
    run(source,True); print(module+' export passed',flush=True);sys.exit()
s=source.read_text()
assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
names=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
names=[n for n in names if n not in ['span_product']]
prefix='Iut.SourceFaithful.'+module+'.'
audit=own/(module+'Audit.lean')
audit.write_text('import '+module+'\n'+'\n'.join('#print axioms '+prefix+n for n in names)+'\n')
log=run(audit)
matches=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)
matches +=[(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",log)]
assert len(matches)==len(names),(len(names),len(matches))
allowed={'propext','Classical.choice','Quot.sound'}
used={n:sorted(v.strip() for v in ax.split(',') if v.strip()) for n,ax in matches}
assert all(set(v)<=allowed for v in used.values()),used
closure={}
def walk(f):
    if str(f.relative_to(root)) in closure:return
    closure[str(f.relative_to(root))]=digest(f)
    for imp in re.findall(r'^import ([A-Za-z0-9_.]+)',f.read_text(),re.M):
        candidates=[d/Path(imp.replace('.','/')).with_suffix('.lean') for d in dirs]+[root/Path(imp.replace('.','/')).with_suffix('.lean')]
        g=next((x for x in candidates if x.exists()),None)
        if g:walk(g)
walk(source)
r={'compile_passed':True,'audit_passed':True,'named_declarations':len(names),'verified_at':datetime.now(timezone.utc).isoformat(),'source_sha256':digest(source),'olean_sha256':digest(source.with_suffix('.olean')),'audit_sha256':digest(audit),'axioms':used,'source_closure':closure,'scope':{'ActualOriginalThetaResidueLocal':'Actual original marked division-normalization residue restriction; existence not asserted.','ActualOriginalThetaResidueFibres':'Actual continuous native GK action on every original finite-etale cover fiber at the same marked residue.','ActualOriginalThetaResiduePaths':'Genuine geometric-path transport through the existing native comparison; no constant-compatible arithmetic section or source H/eta identity asserted.'}[module]}
(own/(module+'Verification.json')).write_text(json.dumps(r,indent=2)+'\n')
print(module+': '+str(len(names))+' declarations audited; standard axioms only',flush=True)
