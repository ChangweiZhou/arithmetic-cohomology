#!/usr/bin/env python3
"""Reproduce the new package only; no full project build or duplicate field census."""
from pathlib import Path
import subprocess,tempfile,json,hashlib,shutil,re,datetime,sys
ROOT=Path(__file__).resolve().parents[1]
PREFIX='RequestProject/Parshin/SourceChannelSeventeen'
SOURCES=ROOT/'docs/Parshin/sources/source_channel_seventeen_20261013/attachment'
DOC=ROOT/'docs/Parshin';manifest=json.loads((SOURCES/'MANIFEST.json').read_text())
for f,h in manifest.items():assert hashlib.sha256((SOURCES/f).read_bytes()).hexdigest()==h,f
runs=[];logs=[]
names=['CycleConsequence','DenominatorCompletion','FiniteShadow','FrobeniusAlgebra','SeventeenJets','SeventeenResidue','SourceSymmetry','ShadowGroupBridge']
paths=[ROOT/PREFIX/(n+'.lean') for n in names]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
for path in paths:
 relative=path.relative_to(ROOT).as_posix();command=['lake','env','lean','-j1']
 if path.name!='KernelAudit.lean':
  artifact=Path('.lake/build/lib/lean')/Path(relative).with_suffix('.olean');(ROOT/artifact).parent.mkdir(parents=True,exist_ok=True)
  command+=['-o',str(artifact)]
 command+=[relative];started=datetime.datetime.now(datetime.timezone.utc).isoformat()
 result=subprocess.run(command,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 logs.append(relative+'\n'+result.stdout)
 runs.append({'source':relative,'started_utc':started,'exit_code':result.returncode,'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'command':command})
 print(relative,result.returncode,flush=True)
 if result.returncode:raise RuntimeError(result.stdout)
audit=logs[-1];assert 'SOURCE_CHANNEL_SEVENTEEN_KERNEL_PASSED' in audit
outputs=[]
with tempfile.TemporaryDirectory(prefix='parshin-source-seventeen-rerun-') as td:
 scratch=Path(td)/'attachment';shutil.copytree(SOURCES,scratch)
 for script,output in [('check_front.py','front_results.json'),('check17.py','check17_results.json')]:
  result=subprocess.run([sys.executable,str(scratch/script)],cwd=scratch,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
  if result.returncode:raise RuntimeError(result.stdout)
  assert (scratch/output).read_bytes()==(SOURCES/output).read_bytes(),output
  data=json.loads((scratch/output).read_text());outputs.append({'script':script,'exact_checks':data['check_count'],'byte_identical_output':output});logs.append(script+'\n'+result.stdout)
proofs=[p for p in (ROOT/PREFIX).glob('*.lean') if p.name!='KernelAudit.lean']
named=sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in proofs)
receipt={'scope':'eight implementation modules, umbrella and kernel audit; no full project build','runs':runs,'named_theorems':named,'kernel_audit':audit,'source_manifest_hashes_verified':len(manifest),'exact_checkers':outputs,'geometric_boundary':['The source cycle theorem is conditional on the actual Prym/Richelot functoriality, section span, covariance and two-primary torsion/descent interfaces.','The concrete odd shadow is a point in Mathlib\u2019s actual elliptic group, with order-eleven proof and a verified coordinate group-law bridge. Identifying the actual cycle specialization with it remains the Frobenius/Poincare geometric input.','Proper smooth weighted models, canonical/Petri lattice identifications and normalized place interpretation remain paper-level arguments.','The coefficient c is not evaluated; no target cycle identification or complete BMY bound is asserted.'],'previous_head':'770fadc07643333fe84dda13309c629a9a5a9c4d'}
(DOC/'SOURCE_CHANNEL_SEVENTEEN_20261013.verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'SOURCE_CHANNEL_SEVENTEEN_20261013.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'named_theorems':named,'steps':len(runs),'exact_checks':sum(o['exact_checks'] for o in outputs),'kernel':'PASS'}),flush=True)
