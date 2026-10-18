from pathlib import Path
import hashlib, json, os, re, subprocess

here=Path(__file__).resolve().parent
root=here.parents[3]
base=root/'verification/source-faithful-restart'
env=dict(os.environ, LEAN_NUM_THREADS='2', LEAN_PATH=f'{here}:{base}', XDG_CACHE_HOME=str(root/'.cache-home'))
source=here/'KummerDefinedIPL.lean'
audit=here/'KummerDefinedIPLAudit.lean'
for path in (source,audit):
    text=path.read_text()
    assert not re.search(r'\b(sorry|admit|axiom)\b',text)
commands=[['lake','env','lean',f'--root={here}','-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(source),'-o',str(here/'KummerDefinedIPL.olean')],
          ['lake','env','lean',f'--root={here}','-DrelaxedAutoImplicit=false','-Dwarn.sorry=true',str(audit)]]
logs=[]
for cmd in commands:
    result=subprocess.run(cmd,cwd=root,env=env,text=True,capture_output=True)
    log=result.stdout+result.stderr
    logs.append(log)
    (here/('KummerDefinedIPL.log' if len(logs)==1 else 'KummerDefinedIPLAudit.log')).write_text(log)
    if result.returncode:
        raise RuntimeError(log)
found=re.findall(r"depends on axioms: \[([^\]]*)\]",logs[1])
axioms=sorted(set(x.strip() for group in found for x in group.split(',') if x.strip()))
assert set(axioms)<= {'propext','Classical.choice','Quot.sound'}, axioms
count=len(re.findall(r'^#print axioms ',audit.read_text(),flags=re.M))
assert count == 11
record={'status':'pass','scope':'Conjugation-defined source diagram calculation only; no arithmetic IUT instance', 'named_declarations_audited':count,'axioms':axioms,
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'audit_sha256':hashlib.sha256(audit.read_bytes()).hexdigest(),
        'source_bindings':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in [root/'references/iut3.pdf',root/'references/Essential_Logical_Structure_of_IUT.pdf',base/'SourceIPLPath.lean',base/'SourceFunctorialDescent.lean']}}
(here/'verification-result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'named_declarations_audited':count,'axioms':axioms}))
