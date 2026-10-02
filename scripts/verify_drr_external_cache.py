#!/usr/bin/env python3
"""Verify the pinned external exported Mathlib cache and support-library artifact hashes."""
import datetime
import hashlib
import json
import pathlib
import shutil

root = pathlib.Path(__file__).resolve().parents[1]
out = root / 'verification/drr-algebra'
out.mkdir(parents=True, exist_ok=True)
cache = pathlib.Path('/tmp/arithmetic-mathlib-exported-8f9d9cff')
manifest_path = cache / 'MANIFEST.json'
expected_manifest = '1d2dc1bba22a82cc97dae97179355fa05d729857296267105f038ee1a9942199'

def digest(path):
    h = hashlib.sha256()
    with path.open('rb') as f:
        for part in iter(lambda: f.read(1024 * 1024), b''):
            h.update(part)
    return h.hexdigest()

assert digest(manifest_path) == expected_manifest
manifest = json.loads(manifest_path.read_text())
assert manifest['mathlib_commit'] == '8f9d9cff6bd728b17a24e163c9402775d9e6a365'
assert manifest['lean_version'] == '4.28.0'
failures = []
for row in manifest['files']:
    rel = pathlib.Path(row['path'])
    assert not rel.is_absolute() and '..' not in rel.parts
    path = cache / rel
    if not path.is_file() or path.stat().st_size != row['bytes'] or digest(path) != row['sha256']:
        failures.append(row['path'])
shutil.copyfile(manifest_path, out / 'EXTERNAL_MATHLIB_ARTIFACT_MANIFEST.json')
support = {}
packages = json.loads((root / 'lake-manifest.json').read_text())['packages']
for package in packages:
    if package['name'] == 'mathlib':
        continue
    folder = root / '.lake/packages' / package['name'] / '.lake/build/lib/lean'
    for artifact in sorted(folder.rglob('*.olean*')):
        if artifact.is_file() and not artifact.name.endswith('.hash'):
            support[package['name'] + '/' + str(artifact.relative_to(folder))] = digest(artifact)
(out / 'EXTERNAL_SUPPORT_ARTIFACT_HASHES.json').write_text(json.dumps(support, indent=2) + '\n')
result = {'checked_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'exported_mathlib_manifest_sha256': expected_manifest,
          'mathlib_artifacts_checked': len(manifest['files']),
          'support_library_artifacts_hashed': len(support),
          'failures': failures, 'passed': not failures,
          'scope': 'Pinned exported Mathlib cache verified against its existing manifest; '
                   'support artifacts hashed, sources pinned by DEPENDENCY_PINS.json. '
                   'This is cache verification, not recompilation of Mathlib.'}
(out / 'EXTERNAL_CACHE_CHECK.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2), flush=True)
raise SystemExit(0 if result['passed'] else 1)
