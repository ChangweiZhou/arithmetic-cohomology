#!/usr/bin/env python3
"""Focused Lean/kernel audit plus byte-preserving reruns of the supplied checks.
Run with Python having SymPy installed. Never invokes a full project build.
"""
from pathlib import Path
import subprocess, tempfile, json, hashlib, shutil, re, datetime
ROOT=Path(__file__).resolve().parents[1]
PREFIX='RequestProject/Parshin/FocusedSectionsDenominator'
SOURCES=ROOT/'docs/Parshin/sources/focused_sections_denominator_20261013/attachment'
DOC=ROOT/'docs/Parshin'
manifest=json.loads((SOURCES/'MANIFEST.json').read_text())
for path,want in manifest.items():
    assert hashlib.sha256((SOURCES/path).read_bytes()).hexdigest()==want,path
runs=[];logs=[]
files=sorted((ROOT/PREFIX).glob('*.lean'))
files=[p for p in files if p.name not in ('DescentIdentities.lean','NormalizationUnits.lean','KernelAudit.lean')]
files += [ROOT/PREFIX/'DescentIdentities.lean',ROOT/PREFIX/'NormalizationUnits.lean',ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
for path in files:
    relative=path.relative_to(ROOT).as_posix()
    command=['lake','env','lean','-j1']
    if path.name!='KernelAudit.lean':
        artifact=ROOT/'.lake/build/lib/lean'/Path(relative).with_suffix('.olean')
        artifact.parent.mkdir(parents=True,exist_ok=True)
        command+=['-o',str(artifact.relative_to(ROOT))]
    command+=[relative]
    start=datetime.datetime.now(datetime.timezone.utc).isoformat()
    result=subprocess.run(command,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    logs.append(relative+'\n'+result.stdout)
    runs.append({'source':relative,'started_utc':start,'exit_code':result.returncode,
                 'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'command':command})
    print(relative,result.returncode,flush=True)
    if result.returncode:raise RuntimeError(result.stdout)
with tempfile.TemporaryDirectory(prefix='parshin-focused-rerun-') as temporary:
    scratch=Path(temporary)/'attachment';shutil.copytree(SOURCES,scratch)
    outputs=[]
    for script in ('check_elliptic_sections.py','check_remaining_branches.py'):
        import sys
        result=subprocess.run([sys.executable,str(scratch/script)],cwd=scratch,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if result.returncode:raise RuntimeError(result.stdout)
        outputs.append(json.loads(result.stdout.strip().splitlines()[-1]));logs.append(script+'\n'+result.stdout)
    for filename in ('elliptic_sections_results.json','remaining_branches_results.json'):
        assert (scratch/filename).read_bytes()==(SOURCES/filename).read_bytes(),filename
proofs=[p for p in (ROOT/PREFIX).glob('*.lean') if p.name!='KernelAudit.lean']
named=sum(len(re.findall(r'^theorem ',p.read_text(),re.M)) for p in proofs)
audit=logs[-3]  # final Lean log, followed by the two checker logs
assert 'FOCUSED_SECTIONS_DENOMINATOR_KERNEL_PASSED' in audit
A=229*1091*11471254229291;P=17*90040339
assert A**3<P**7
receipt={'scope':'focused module compilation and kernel audit; no full project build',
 'runs':runs,'named_theorems':named,'kernel_audit':audit,
 'archive_manifest_hashes_verified':len(manifest),'exact_checkers':outputs,
 'rerun_outputs_byte_identical':True,'exact_integer_margin':{'A':A,'P':P,'A_cubed_lt_P_seventh':True},
 'limits':['No identification of the actual cycle point Q_e with R1/R2.',
 'No formal Jacobian isogeny, rational Mordell-Weil rank, canonical-height theorem, or 17-adic analytic log construction.',
 'Proper stable modification and the interpretation of thicknesses/place weights remain geometric inputs.',
 'The two exceptional J branches at 17, other places, and rigorous archimedean metric terms remain unresolved.',
 'The negative number is a selected boundary subtotal, not a full BMY score.']}
(DOC/'FOCUSED_SECTIONS_DENOMINATOR_20261013.verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'FOCUSED_SECTIONS_DENOMINATOR_20261013.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'named_theorems':named,'modules':len(runs),'exact_checks':sum(o['exact_checks'] for o in outputs),'kernel':'PASS'}),flush=True)
