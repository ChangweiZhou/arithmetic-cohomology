from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess

root = Path.cwd()
own = root / 'verification/source-faithful-restart/workers/shifts-she'
name = 'ActualOriginalThetaMarkedPathWitness'
source = own / (name + '.lean')
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
attempt = json.loads((own / (name + 'Attempts.json')).read_text())['attempts'][-1]
assert attempt['exit_code'] == 0 and attempt['state'] == 'compiled'
assert attempt['source_sha256'] == digest(source)
assert attempt['log_sha256'] == digest(own / (name + '.log'))
assert source.with_suffix('.olean').exists()
assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b', source.read_text(), re.M)
names = re.findall(r'^(?:local )?(?:def|abbrev|theorem|instance)\s+(\w+)', source.read_text(), re.M)
expected = {'Iut.SourceFaithful.' + name + '.' + n for n in names}
audit = own / (name + 'Audit.lean')
audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + n + '\n' for n in sorted(expected)))
env = dict(os.environ, LEAN_NUM_THREADS='2', XDG_CACHE_HOME=str(root / '.cache-home'),
           LEAN_PATH=':'.join(map(str, [own, own.parent / 'hull-quotient',
                                     own.parent / 'descent-ipl', own.parent / 'volume-comparison',
                                     own.parents[1]])))
with audit.with_suffix('.log').open('w') as log:
    result = subprocess.run(['lake', 'env', 'lean', '--root=' + str(own), '-DElab.async=false',
                             '-Dwarn.sorry=true', str(audit)], env=env, stdout=log, stderr=subprocess.STDOUT)
assert result.returncode == 0, audit.with_suffix('.log').read_text()
text = audit.with_suffix('.log').read_text()
matched = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
matched += [(n, '') for n in re.findall(r"'([^']+)' does not depend on any axioms", text)]
axioms = {n: sorted(a.strip() for a in aa.split(',') if a.strip()) for n, aa in matched}
assert len(matched) == len(expected) and set(axioms) == expected
assert all(set(a) <= {'propext', 'Classical.choice', 'Quot.sound'} for a in axioms.values())
record = {'verified_at': datetime.now(timezone.utc).isoformat(), 'compile_passed': True,
          'audit_passed': True, 'named_declarations': len(expected), 'axioms': axioms,
          'source_sha256': digest(source), 'olean_sha256': digest(source.with_suffix('.olean')),
          'compile_log_sha256': digest(own / (name + '.log')),
          'audit_sha256': digest(audit), 'audit_log_sha256': digest(audit.with_suffix('.log')),
          'original_residue_witness_instantiated': False,
          'arithmetic_projection_witness_instantiated': False,
          'ordinary_geometric_path_instantiated': False,
          'pointing_assumed': False, 'pointing_derived_from_actual_section_naturality': True,
          'scope': 'Literal original ALL-cover forget-action/basechange functor and actual geometric endpoint algebras with A.constants fixed first. Constructed finite constant sections; their actual endpoint values and unit-fiber singleton force IsNativeConstantPointed for the restricted genuine ordinary geometric path. Original S and A are supplied; beta is an actual NatIso on the larger ordinary geometric finite-etale category. Its connected-scheme path existence and original S/A existence are separate earlier-source applications, not supplied or hidden by this bridge. No canonical eta/theta-link/U/SHE/E1/E2/Cor3.12 conclusion.'}
(own / (name + 'Verification.json')).write_text(json.dumps(record, indent=2) + '\n')
print('PASS ' + str(len(expected)) + ' original geometric-basechange/constant-section declarations; standard axioms only', flush=True)
