from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess

root = Path.cwd()
own = root / 'verification/source-faithful-restart/workers/shifts-she'
name = 'ActualOriginalThetaMarkedPathExistence'
source = own / (name + '.lean')
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
attempt = json.loads((own / (name + 'Attempts.json')).read_text())['attempts'][-1]
assert attempt['exit_code'] == 0 and attempt['state'] == 'compiled'
assert attempt['source_sha256'] == digest(source)
assert attempt['log_sha256'] == digest(own / (name + '.log'))
assert source.with_suffix('.olean').exists()
assert not re.search(r'^\s*(?:axiom|opaque|sorry|admit)\b', source.read_text(), re.M)
names = re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)', source.read_text(), re.M)
assert len(names) == 6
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
deps = [own / 'ActualOriginalThetaMarkedPathWitnessVerification.json',
        own.parent / 'hull-quotient/original-theta-affine-scheme-path-verification-result.json']
record = {'verified_at': datetime.now(timezone.utc).isoformat(), 'compile_passed': True,
          'audit_passed': True, 'named_declarations': len(expected), 'axioms': axioms,
          'source_sha256': digest(source), 'olean_sha256': digest(source.with_suffix('.olean')),
          'compile_log_sha256': digest(own / (name + '.log')),
          'audit_sha256': digest(audit), 'audit_log_sha256': digest(audit.with_suffix('.log')),
          'scoped_prerequisite_certificates': {str(p.relative_to(root)): digest(p) for p in deps},
          'source_residue_S_assumed_supplied': True, 'source_arithmetic_A_assumed_supplied': True,
          'connected_geometric_base_assumed': True, 'path_assumed': False,
          'pointing_assumed': False, 'arithmetic_square_assumed': False,
          'path_constructed_from_ordinary_scheme_theorem': True,
          'scope': 'Given SAME original residue S, fixed source arithmetic A, and ConnectedSpace of literal nativeAffine.R tensor_K actual Omega_p, constructs an actual ordinary geometric path using proved scheme fiber-functor isomorphism; canonical ULift preserves original scalar map and every cover fiber. Restricts to ALL original equivariant covers; actual constant sections derive relative pointing and the SAME arithmetic section square. No beta/hm/hconstants/square premise. Original S/A/geometric connectedness existence/applicability are not proved by this consumer; no canonical eta/Theta-link/U/SHE/E1/E2/Cor3.12 conclusion.'}
(own / (name + 'Verification.json')).write_text(json.dumps(record, indent=2) + '\n')
print('PASS actual original relative-path existence consumer6; standard axioms only; S/A/connectedness explicit', flush=True)
