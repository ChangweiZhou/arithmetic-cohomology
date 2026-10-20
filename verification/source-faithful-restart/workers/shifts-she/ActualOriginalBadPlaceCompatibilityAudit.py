from pathlib import Path
import os,subprocess,json,re,hashlib
from datetime import datetime,timezone
root=Path.cwd();own=root/'verification/source-faithful-restart/workers/shifts-she'
dirs=[own,own.parent/'hull-quotient',own.parent/'descent-ipl',own.parent/'volume-comparison',own.parents[1]]
env=dict(os.environ,LEAN_NUM_THREADS='2',XDG_CACHE_HOME=str(root/'.cache-home'),LEAN_PATH=':'.join(map(str,dirs)))
mods=['ActualOriginalBadPlaceCompatibility','ActualOriginalBadPlaceCompatibilityConcrete']
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
ns={}
for m in mods:
    s=(own/(m+'.lean')).read_text()
    assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b',s,re.M)
    ns[m]=re.findall(r'^(?:@\[[^\n]+\]\s*)?(?:(?:local|noncomputable)\s+)?(?:abbrev|def|theorem|lemma|instance|structure)\s+(\w+)',s,re.M)
audit=own/'ActualOriginalBadPlaceCompatibilityAudit.lean'
audit.write_text('import ActualOriginalBadPlaceCompatibilityConcrete\n'+''.join('#print axioms Iut.SourceFaithful.'+m+'.'+n+'\n' for m,nn in ns.items() for n in nn))
with audit.with_suffix('.log').open('w') as f:r=subprocess.run(['lake','env','lean','--root='+str(own),'-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)],env=env,stdout=f,stderr=subprocess.STDOUT)
assert r.returncode==0,audit.with_suffix('.log').read_text()
s=audit.with_suffix('.log').read_text();matched=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
matched +=[(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",s)]
expected={'Iut.SourceFaithful.'+m+'.'+n for m,nn in ns.items() for n in nn}
assert len(matched)==len(expected)
used={n:sorted(a.strip() for a in aa.split(',') if a.strip()) for n,aa in matched}
assert set(used)==expected
assert all(set(aa)<={'propext','Classical.choice','Quot.sound'} for aa in used.values())
inspect=own/'ActualOriginalBadPlaceCompatibilityInspect.log';log=inspect.read_text()
tower=log.split('theorem Iut.InitialThetaData.towerModK',1)[1].split('def Iut.InitialThetaData.V',1)[0]
v=log.split('def Iut.InitialThetaData.V',1)[1].split('theorem Iut.ValuationSection.sectFin_liesOver',1)[0]
assert 'InitialThetaData.algebraModK' not in tower
assert 'IntermediateField.instSMulSubtypeMem' in tower
assert 'InitialThetaData.algebraModK' in v
closure={}
def walk(f):
    k=str(f.relative_to(root))
    if k in closure:return
    closure[k]=digest(f)
    for i in re.findall(r'^import ([A-Za-z0-9_.]+)',f.read_text(),re.M):
        ps=[d/Path(i.replace('.','/')).with_suffix('.lean') for d in dirs]+[root/Path(i.replace('.','/')).with_suffix('.lean')]
        p=next((p for p in ps if p.exists()),None)
        if p:walk(p)
walk(own/(mods[-1]+'.lean'))
record={'verified_at':datetime.now(timezone.utc).isoformat(),'compile_passed':True,'audit_passed':True,'named_declarations':len(expected),'modules':{m:{'named_declarations':len(ns[m]),'source_sha256':digest(own/(m+'.lean')),'olean_sha256':digest(own/(m+'.olean')),'log_sha256':digest(own/(m+'.log'))} for m in mods},'axioms':used,'audit_sha256':digest(audit),'audit_log_sha256':digest(audit.with_suffix('.log')),'inspected_stored_tower_does_not_mention_carried_algebra':True,'inspected_valuation_section_uses_carried_algebra':True,'inspection_sha256':digest(inspect),'source_closure':closure,'scope':'Exact original F_mod to F to K scalar-map compatibility and its equivalence to the correctly explicit carried scalar tower; derived original hw-to-hb implication. Direct genuine EllipticCurveData.thetaData application proves compatibility by construction, without an extra badness premise. Arbitrary existing InitialThetaData still needs compatibility or corrected field typing. No canonical eta, horizontal Theta-link, all-log membership or height comparison claimed.'}
(own/'ActualOriginalBadPlaceCompatibilityVerification.json').write_text(json.dumps(record,indent=2)+'\n')
print(str(len(expected))+' new declarations audited; standard axioms only; exact stored-instance discrepancy recorded',flush=True)
