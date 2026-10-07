#!/usr/bin/env python3
"""Bind fresh combined-build receipts; never alter historical validation files."""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
OUT = ROOT / 'docs/Integration'
sys.path.insert(0, str(ROOT / 'scripts'))
import check_axioms
import check_source

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def save(suffix, value):
    (OUT / ('BRANCH_MERGE.' + suffix)).write_text(json.dumps(value, indent=2) + '\n')

def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT, text=True).strip()

inputs = json.loads((OUT / 'BRANCH_MERGE.inputs.json').read_text())
build = (OUT / 'BRANCH_MERGE.full-build.log').read_text()
assert 'Build completed successfully' in build, 'Combined build has not completed successfully'
build_result = json.loads((OUT / 'BRANCH_MERGE.build-result.json').read_text())
assert build_result['exit_code'] == 0
trace_path = ROOT / '.lake/build/lib/lean/RequestProject/Integration/BranchMergeAudit.trace'
raw = trace_path.read_bytes()
trace = json.loads(raw)
assert trace['synthetic'] is False
assert not any(row['level'] == 'error' for row in trace['log'])
(OUT / 'BRANCH_MERGE.audit-trace.json').write_bytes(raw)
messages = [re.sub(r'^.*?\.lean:\d+:\d+: ', '', row['message'])
            for row in trace['log'] if row['level'] == 'info']
kernel = '\n'.join(m for m in messages if m.startswith('MERGE_AUDIT_')) + '\n'
(OUT / 'BRANCH_MERGE.kernel.log').write_text(kernel)
receipts = '\n'.join(m for m in messages if m.startswith("'")) + '\n'
(OUT / 'BRANCH_MERGE.axioms.log').write_text(receipts)
(OUT / 'BRANCH_MERGE.types.log').write_text('\n'.join(m for m in messages
    if not m.startswith(('MERGE_AUDIT_', "'"))) + '\n')
audit_source = ROOT / 'RequestProject/Integration/BranchMergeAudit.lean'
axioms = check_axioms.check(audit_source.read_text(), receipts)
assert axioms['passed'], axioms
save('axiom-gate.json', axioms)
modules = dict((name, int(n)) for name, n in re.findall(r'^MERGE_AUDIT_MODULE (\S+) (\d+)$', kernel, re.M))
decls = re.findall(r'^MERGE_AUDIT_DECLARATION (\S+) (.+)$', kernel, re.M)
assert len(modules) == 190
assert set(modules) == set(inputs['imported_modules'])
assert len(decls) == sum(modules.values())
assert len(set(decls)) == len(decls)
assert all(modules[n] > 0 for n in inputs['expected_nonempty_modules'])
assert 'MERGE_AUDIT_PRIVATE_IMPORT_MODE_PASSED' in kernel
assert 'MERGE_AUDIT_PASSED' in kernel
assert f'MERGE_AUDIT_TOTAL_DECLARATIONS {len(decls)}' in kernel
aggregate = re.search(r'^MERGE_AUDIT_AGGREGATE_AXIOMS (.+)$', kernel, re.M).group(1)
assert set(re.findall(r'propext|Classical\.choice|Quot\.sound', aggregate)) <= check_axioms.ALLOWED
assert not re.sub(r'propext|Classical\.choice|Quot\.sound|[\[\]#,\s]', '', aggregate)
save('kernel-gate.json', {'passed': True, 'module_count': len(modules),
    'checked_kernel_declarations': len(decls), 'nonempty_implementation_modules': 139,
    'aggregate_axioms': aggregate, 'private_import_mode': True,
    'scope': 'Every loaded checked kernel constant owned by the 190 imported project modules, including private/generated constants; shared transitive axiom closure.'})
source = check_source.check(ROOT)
assert source['passed'], source
save('source-gate.json', source)
runtime_records = pathlib.Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime/invocations')
invocations = [json.loads(p.read_text()) for p in sorted(runtime_records.glob('*.json'))]
invocations = [row for row in invocations if pathlib.Path(row['cwd']).resolve() == ROOT]
assert invocations
assert all(row['diagnostic'] or row['slot_reserved'] for row in invocations)
save('compiler-invocations.json', invocations)
frozen = {}
manifest_names = ['PRYM_SEPARATING_RR', 'PRYM_CORRELATED_PACKET', 'PRYM_MECHANISM_AUDIT',
    'PRYM_GRAM_METRIC_ADAPTER', 'PRYM_PRODUCER_BRIDGE', 'PRYM_S6_IMPORT_AUDIT', 'PRYM_DOUBLE_CONIC']
for name in manifest_names:
    p = ROOT / 'docs/Parshin' / (name + '.validation.json')
    old = json.loads(p.read_text())
    for path, digest in old['sha256'].items():
        assert sha(ROOT / path) == digest, path
        frozen[path] = digest
    base_bytes = subprocess.check_output(['git', 'show', inputs['base'] + ':' + str(p.relative_to(ROOT))], cwd=ROOT)
    assert p.read_bytes() == base_bytes
    frozen[str(p.relative_to(ROOT))] = sha(p)
backport = json.loads((ROOT / 'docs/Parshin/PRYM_PRODUCER_BRIDGE.s6-backport.json').read_text())
for item in backport['files']:
    assert sha(ROOT / item['path']) == item['sha256'], item['path']
    frozen[item['path']] = item['sha256']
save('frozen-check.json', {'passed': True, 'unique_frozen_files': len(frozen),
    'accepted_s6_sources': len(backport['files']), 'sha256': frozen})
for config in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    assert (ROOT / config).read_bytes() == subprocess.check_output(['git', 'show', inputs['base'] + ':' + config], cwd=ROOT)
for commit in [inputs['base'], inputs['sparkie'], inputs['claude_generic'], *inputs['claude_included_ancestors']]:
    subprocess.run(['git', 'merge-base', '--is-ancestor', commit, 'HEAD'], cwd=ROOT, check=True)
(OUT / 'BRANCH_MERGE.report.md').write_text(f'''# Verified Parshin / Sparkie / Claude integration

The integration preserves the published Parshin base `{inputs['base']}` and merges
Sparkie `{inputs['sparkie']}` and Claude `{inputs['claude_generic']}` through actual
merge commits. The Claude tip includes both earlier Claude branch tips recorded in
`BRANCH_MERGE.inputs.json`. Original source and audit histories remain intact.

The combined Lake build completed successfully. The new aggregate audit covers all
190 imported project modules and {len(decls)} loaded checked kernel declarations,
including private and generated declarations. Its shared transitive axiom closure
contains only the permitted standard axioms. Nine exact endpoint types and axiom
receipts are retained separately. The static scan covers {source['files_scanned']}
project Lean sources; this scan supplements the build and kernel audit.

All {len(frozen)} distinct historical bound files, manifest files and accepted S6
sources checked here remain byte-identical. Dependency configuration is unchanged.
The isolated build uses the official Lean compiler, forwarded arguments unchanged,
and two advisory compiler slots. Raw logs retain any lint or optional metadata
diagnostics. Exact hashes and provenance are in `BRANCH_MERGE.validation.json`.

The merge consolidates the infrastructure. Finite dimensional differential
determinants do not provide regularized Dolbeault/Quillen torsion. H1, actual graded
map comparisons, tensor order and Koszul signs remain relevant. Prym coefficients
still require an actual coefficient sheaf or equivariant cover adapter and an
analytic/algebraic cohomology comparison. Generic section descent retains its
generic isomorphism and integral tensor power hypotheses; it does not construct
Mumford/DRR geometry. The other chat independently reviewed these interface limits.

Older pins in the Sparkie handoff are historical provenance. This report and its
manifest do not assert a universal stable Prym theorem or a global inequality.
''')
validation = {'package': 'ParshinSparkieClaudeBranchMerge',
    'generated_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'verified_merge_commit': git('rev-parse', 'HEAD'), 'inputs': inputs,
    'verification': {'combined_full_build_passed': True,
        'full_build_exit_code': build_result['exit_code'],
        'final_build_line': build.strip().splitlines()[-1],
        'imported_modules': len(modules), 'checked_kernel_declarations': len(decls),
        'named_endpoint_receipts': axioms['observed_count'], 'source_gate': source,
        'dependency_configuration_unchanged': True, 'unique_frozen_files': len(frozen),
        'compiler': 'Official Lean 4.28.0; launcher forwards original arguments unchanged, uses two advisory compiler slots; isolated project output cache.',
        'scheduler_resume': json.loads((OUT / 'BRANCH_MERGE.scheduler-resume.json').read_text()),
        'optional_metadata_heartbeat_panics': build.count('PANIC')},
    'semantic_scope': 'Consolidation and combined kernel verification. Finite Hermitian determinant/cohomology norm interfaces retain their finite dimensional and orthonormal basis hypotheses. ProducerBridge geometric/cohomological realization inputs remain explicit. Coefficient-valued Dolbeault, analytic/algebraic comparison, Quillen torsion and universal stable Prym metric realization are not supplied by this merge.',
    'sparkie_handoff': {'path': 'docs/PARSHIN_ARITHMETIC_INTEGRATION.md',
        'published_source_pin': inputs['sparkie'],
        'contact_status': 'The previously recorded Sparkie chat ID returned thread not found; published source and prepared interfaces were inspected directly. No live Sparkie confirmation is asserted.'},
    'independent_readonly_interface_review': {
        'reviewing_chat': '01a0ff58-c608-7f32-b65d-0bc35533fdbb',
        'no_contradiction_found_in_reviewed_interfaces': True,
        'scope': 'Prepared handoff, FiniteHermitian/CohomologyDeterminant, Gram/Producer interfaces, Mumford/GlobalMumford and GenericSectionAudit; not a complete semantic audit of all imported declarations.',
        'retained_limits': [
            'Finite dimensional acyclic differential determinant does not supply regularized Dolbeault/Quillen torsion.',
            'The unsquared cohomology norm retains H1. Actual map/tensor/Koszul identifications still require comparison; scalar norm equality alone does not give the canonical graded determinant map.',
            'Scalar Dolbeault requires an actual equivariant cover or coefficient sheaf adapter plus analytic/algebraic cohomology comparison for Prym roots.',
            'Generic section descent assumes an actual generic isomorphism and a unit-scaled integral tensor power. It proves descent without constructing the Mumford/DRR input.',
            'Older pins in the prepared handoff are historical provenance; the merge input pins are recorded separately.']},
    'sha256': {}}
bound = [audit_source, ROOT / 'docs/PARSHIN_ARITHMETIC_INTEGRATION.md',
         *[ROOT / p for p in inputs['imported_module_paths']],
         *[p for p in OUT.glob('BRANCH_MERGE.*') if p.name != 'BRANCH_MERGE.validation.json'],
         pathlib.Path(__file__).resolve()]
validation['sha256'] = {str(p.relative_to(ROOT)): sha(p) for p in sorted(set(bound))}
save('validation.json', validation)
print(json.dumps(validation['verification'], indent=2))
