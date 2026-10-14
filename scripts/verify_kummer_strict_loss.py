#!/usr/bin/env python3
"""Reproduce the attachment and focused Lean package without a full build."""
from pathlib import Path
import datetime
import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
PREFIX = 'RequestProject/Parshin/KummerStrictLoss'
DOC = ROOT/'docs/Parshin'
SOURCE = DOC/'sources/kummer_strict_loss_20261014/attachment'
NAMES = ['RationalIdentities','ValuationLaws','LocalContact','ValuationTheorem',
         'ActualKummerPoint','ActualContact','PoleCertificates','GlobalAccount','StrictSwitchLoss']
runs, logs = [], []
manifest = json.loads((SOURCE/'MANIFEST.json').read_text())
for filename, sha in manifest.items():
    assert hashlib.sha256((SOURCE/filename).read_bytes()).hexdigest() == sha
with tempfile.TemporaryDirectory(prefix='kummer-strict-loss-reproduce-') as td:
    scratch = Path(td)/'attachment'
    shutil.copytree(SOURCE, scratch)
    exact = subprocess.run([sys.executable,str(scratch/'check_kummer_budget.py')], cwd=scratch,
                           text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    assert exact.returncode == 0, exact.stdout
    assert (scratch/'RESULTS.json').read_bytes() == (SOURCE/'RESULTS.json').read_bytes()
    logs.append('attachment/check_kummer_budget.py\n'+exact.stdout)
result = json.loads((SOURCE/'RESULTS.json').read_text())
cert = subprocess.run([sys.executable,'scripts/check_kummer_pole_certificates.py'],cwd=ROOT,
                      text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
assert cert.returncode == 0, cert.stdout
logs.append('scripts/check_kummer_pole_certificates.py\n'+cert.stdout)
paths = [ROOT/PREFIX/(n+'.lean') for n in NAMES]+[ROOT/(PREFIX+'.lean'),ROOT/PREFIX/'KernelAudit.lean']
for path in paths:
    relative = path.relative_to(ROOT).as_posix()
    command = ['lake','env','lean','-j1']
    if path.name != 'KernelAudit.lean':
        artifact = Path('.lake/build/lib/lean')/Path(relative).with_suffix('.olean')
        (ROOT/artifact).parent.mkdir(parents=True,exist_ok=True)
        command += ['-o',str(artifact)]
    command += [relative]
    start = time.monotonic()
    compiled = subprocess.run(command,cwd=ROOT,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    logs.append(relative+'\n'+compiled.stdout)
    runs.append({'source':relative,'command':command,'exit_code':compiled.returncode,
                 'seconds':round(time.monotonic()-start,3),
                 'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest()})
    print(relative,compiled.returncode,flush=True)
    if compiled.returncode:
        print(compiled.stdout,flush=True)
        raise SystemExit(compiled.returncode)
audit = logs[-1]
assert 'KUMMER_STRICT_LOSS_KERNEL_PASSED' in audit
named = sum(len(re.findall(r'^theorem ',(ROOT/PREFIX/(n+'.lean')).read_text(),re.M)) for n in NAMES)
receipt = {'scope':'nine implementation modules, umbrella and kernel audit; no full repository build',
           'verified_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'previous_head':'dfa0c7f69162740212711cc1f6860f2f4e3dd343',
           'attachment_zip_sha256':'852a0e16722ea8b77549f7446e7a12a69977672938bf445619ef60ed9baf2dca',
           'runs':runs,'named_theorems':named,'kernel_audit':audit,
           'source_manifest_hashes_verified':len(manifest),'attachment_output_byte_identical':True,
           'exact_check_groups':result['named_check_groups'],'valuation_tests':result['valuation_tests'],
           'chamber_integer_samples':result['chamber_integer_samples'],
           'bezout_polynomial_certificates_recomputed':4,
           'finite_height_approximation':result['actual_row_good_finite_height'],
           'lean_toolchain':(ROOT/'lean-toolchain').read_text().strip(),
           'formal_boundary':[
               'The universal coordinate valuation formula is proved using actual Mathlib AddValuation, without finite depth, ramification or case-classification hypotheses.',
               'The specific actual RM-field elliptic point is constructed, its coordinates are identified with the scaled actual R1 coordinates, and its actual double has the stated Kummer coordinate.',
               'The Neron local-height interpretation, canonical-height quadratic law and global decomposition remain external mathematical inputs; no actual Neron-height implementation is fabricated.',
               'Strict ordinary-score loss is derived from the full-orbit stable-chart ledger, bounded exceptional source terms, Noether identity, fixed-degree isogeny bound and analytic bounds, all explicit. Proper stable families and Wilms theorem are not newly formalized.',
               'No Ceresa/Poincare identification, coefficient c, effective finite-row rejection, full canonical-height value or BMY theorem is claimed.',
               'Exact resultant/discriminant exponents are reproduced by the supplied checker; Lean proves stronger required no-common-zero and coprimality certificates, not those determinant values.']}
(DOC/'KUMMER_STRICT_LOSS_20261014.verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
(DOC/'KUMMER_STRICT_LOSS_20261014.focused-check.txt').write_text('\n'.join(logs))
print(json.dumps({'named_theorems':named,'compile_audit_steps':len(runs),
                  'exact_check_groups':result['named_check_groups'],'valuation_tests':result['valuation_tests'],
                  'chamber_samples':result['chamber_integer_samples'],'kernel':'PASS'}),flush=True)
