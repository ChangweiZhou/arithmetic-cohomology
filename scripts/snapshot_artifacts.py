#!/usr/bin/env python3
"""Back up only successful, hash-matched project artifacts and their evidence."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
out = root / 'verification/aristotle-consolidation'
checks = json.loads((out / 'CHECKS.json').read_text())
files = set()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
rows = []
for row in checks['modules']:
    if row.get('exit_code') != 0 or not row.get('source_unchanged'):
        continue
    rel = Path(*row['module'].split('.'))
    source = root / rel.with_suffix('.lean')
    artifact = root / '.lake/build/lib/lean' / rel.with_suffix('.olean')
    assert sha(source) == row['source_sha256'], source
    assert sha(artifact) == row['olean_sha256'], artifact
    if '#print axioms' in source.read_text():
        assert row.get('axiom_audit', {}).get('passed') is True, row['module']
    files.add(source)
    files.update(artifact.parent.glob(rel.name + '.*'))
    files.add(out / row['log'])
    files.add(out / 'receipts' / (row['module'] + '.json'))
    rows.append(row)
for relative in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']:
    files.add(root / relative)
files.update((root / 'RequestProject').rglob('*.lean'))
files.update(p for p in (out / 'attempts').rglob('*') if p.is_file())
files.update((root / 'scripts').glob('*.py'))
files.update((root / 'docs').glob('*.md'))
snapshot = out / 'ARTIFACT_CHECKPOINT.json'
snapshot.write_text(json.dumps(checks, indent=2) + '\n')
files.update(p for p in out.glob('*.json') if p.name != 'CHECKS.json')
files.update((root / 'verification/iteration-2-fresh').glob('*.json'))
created = datetime.datetime.now(datetime.timezone.utc).isoformat()
manifest_path = out / 'ARTIFACT_BACKUP_MANIFEST.json'
manifest = {'created_at_utc': created,
            'scope': 'Scoped canonical integration sources plus only completed verified project artifacts; no Mathlib packages',
            'source_files': len(list((root / 'RequestProject').rglob('*.lean'))),
            'completed_modules': len(rows), 'total_integration_scope': checks['total'],
            'integration_passed': checks['passed'],
            'lean': checks['lean_version'], 'mathlib': checks['mathlib_commit'],
            'lean_toolchain_sha256': checks['toolchain_sha256'],
            'lake_manifest_sha256': checks['manifest_sha256'],
            'restore_contract': 'Require matching pinned Lean and Mathlib, then validate every archive member SHA256. ARTIFACT_CHECKPOINT.json records each source hash, recursive project-import input hash and primary artifact hash. The build supervisor recomputes the import hashes before reuse; all compiled artifact parts are separately hashed below.',
            'sha256': {str(p.relative_to(root)): sha(p) for p in sorted(files)
                       if p != manifest_path}}
manifest_path.write_text(json.dumps(manifest, indent=2) + '\n')
files.add(manifest_path)
args.output.parent.mkdir(parents=True, exist_ok=True)
with tarfile.open(args.output, 'w:gz', compresslevel=6) as archive:
    for p in sorted(files):
        archive.add(p, arcname=str(p.relative_to(root)), recursive=False)
with tarfile.open(args.output, 'r:gz') as archive:
    for relative, digest in manifest['sha256'].items():
        assert hashlib.sha256(archive.extractfile(relative).read()).hexdigest() == digest, relative
print(json.dumps({'path': str(args.output.resolve()), 'bytes': args.output.stat().st_size,
                  'sha256': sha(args.output), 'completed_modules': len(rows),
                  'verified_entries': len(manifest['sha256'])}))
