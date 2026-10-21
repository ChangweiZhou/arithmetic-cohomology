"""Regression tests use temporary fixtures and mocked processes, never Lake/Lean."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase, main
from unittest.mock import patch
from types import SimpleNamespace
import contextlib
import io
import json
import audit
import check


class ValidationTests(TestCase):
    def setUp(self):
        self.temp = TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.here = self.root / 'verification/source-faithful-restart/local-continuation-20261020'
        self.here.mkdir(parents=True)
        self.work = self.here.parent / 'workers/shifts-she'
        self.work.mkdir(parents=True)
        self.out = self.here.parent / '.worker-build'
        self.out.mkdir()
        self.source = self.work / 'LocalGood.lean'
        self.source.write_text('theorem good : True := by trivial\n')
        self.log = self.here / 'logs/LocalGood.log'
        self.log.parent.mkdir()
        self.log.write_text("'good' depends on axioms: [propext]\n")
        self.output = self.out / 'LocalGood.olean'
        self.output.write_text('fixture, not a Lean artifact')
        self.record = {
            'module': 'LocalGood', 'source': str(self.source.relative_to(self.root)),
            'source_sha256': audit.sha(self.source), 'log_sha256': audit.sha(self.log),
            'olean_sha256': audit.sha(self.output), 'exit_code': 0, 'accepted': True,
            'key': 'context-key', 'finished_at': '2026-10-21T00:00:00+00:00'}
        self.patchers = [patch.object(check, k, v) for k, v in {
            'ROOT': self.root, 'HERE': self.here, 'SFR': self.here.parent,
            'DIRS': [self.work], 'OUT': self.out, 'RECORD': self.here / 'checks.json'}.items()]
        for p in self.patchers:
            p.start(); self.addCleanup(p.stop)

    def save(self, records, name='checks.json'):
        (self.here / name).write_text(json.dumps({'checks': records}))

    def inspect(self):
        return audit.inspect(self.root, self.here)

    def test_empty_targets_rejected_before_lake(self):
        with patch.object(check.sys, 'argv', ['check.py']), patch.object(check.subprocess, 'check_output') as proc:
            with self.assertRaisesRegex(RuntimeError, 'At least one'): check.main()
            proc.assert_not_called()

    def test_unknown_target_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'Missing worker'): check.preflight(['LocalMissing'])

    def test_invalid_module_rejected(self):
        with self.assertRaisesRegex(RuntimeError, 'Invalid module'): check.preflight(['../escape'])

    def test_nested_comments_and_multiple_imports(self):
        self.source.write_text('/- outer /- inner -/ import LocalMissing -/\npublic import Mathlib Lean\n-- import Bad\n')
        self.assertEqual(check.imports(self.source), ['Mathlib', 'Lean'])
        self.assertEqual(check.preflight(['LocalGood']), {'LocalGood'})

    def test_missing_import_rejected(self):
        self.source.write_text('import Mathlib LocalMissing\n')
        with self.assertRaisesRegex(RuntimeError, 'Missing worker'): check.preflight(['LocalGood'])

    def test_cycle_rejected(self):
        self.source.write_text('import LocalOther\n')
        (self.work / 'LocalOther.lean').write_text('import LocalGood\n')
        with self.assertRaisesRegex(RuntimeError, 'cycle'): check.preflight(['LocalGood'])

    def test_duplicate_source_rejected(self):
        other = self.root / 'other'; other.mkdir()
        (other / self.source.name).write_text('')
        with patch.object(check, 'DIRS', [self.work, other]):
            with self.assertRaisesRegex(RuntimeError, 'Ambiguous'): check.preflight(['LocalGood'])

    def test_matching_cache_accepted(self):
        self.assertTrue(check.cache_usable(self.record, self.source, self.output, 'context-key'))

    def test_legacy_cache_not_adopted(self):
        for field in ('key', 'accepted'):
            record = dict(self.record); record.pop(field)
            self.assertFalse(check.cache_usable(record, self.source, self.output, 'context-key'))

    def test_context_change_invalidates_cache(self):
        self.assertFalse(check.cache_usable(self.record, self.source, self.output, 'different-context'))

    def test_tampered_log_invalidates_cache(self):
        self.log.write_text('changed')
        self.assertFalse(check.cache_usable(self.record, self.source, self.output, 'context-key'))

    def test_unexpected_axiom_invalidates_cache_even_when_hashed(self):
        self.log.write_text("'good' depends on axioms: [newAxiom]\n")
        self.record['log_sha256'] = audit.sha(self.log)
        self.assertFalse(check.cache_usable(self.record, self.source, self.output, 'context-key'))

    def test_timestamp_not_file_order_determines_latest(self):
        newer = dict(self.record, finished_at='2026-10-21T01:00:00Z', exit_code=1)
        self.assertEqual(audit.latest_records([newer, self.record])['LocalGood']['exit_code'], 1)

    def test_completed_at_timestamp_supported(self):
        record = dict(self.record)
        record['completed_at'] = record.pop('finished_at')
        self.assertEqual(audit.latest_records([record])['LocalGood'], record)

    def test_missing_timestamp_rejected(self):
        record = dict(self.record); record.pop('finished_at')
        with self.assertRaisesRegex(ValueError, 'no completion timestamp'):
            audit.latest_records([record])

    def test_failed_component_not_counted(self):
        self.save([dict(self.record, exit_code=1)])
        result = self.inspect()
        self.assertEqual(result['completed_components'], 0)
        self.assertTrue(result['problems'])

    def test_mismatched_component_not_counted(self):
        self.save([self.record]); self.source.write_text('changed')
        result = self.inspect()
        self.assertEqual(result['completed_components'], 0)
        self.assertEqual(result['printed_axiom_audits'], 0)
        self.assertTrue(result['problems'])

    def test_empty_audit_fails(self):
        self.assertTrue(self.inspect()['problems'])

    def test_conjugacy_records_included(self):
        self.save([self.record], 'aristotle-conjugacy-check.json')
        result = self.inspect()
        self.assertFalse(result['problems'])
        self.assertEqual(result['completed_components'], 1)
        self.assertEqual(result['printed_axiom_audits'], 1)

    def test_historical_dependency_is_not_a_target_cache(self):
        self.assertTrue(check.historical_dependency_usable(self.record, self.source, self.output, 'context-key'))
        self.assertFalse(check.historical_dependency_usable(self.record, self.source, self.output, 'context-key', True))
        legacy = dict(self.record); legacy.pop('accepted')
        self.assertTrue(check.historical_dependency_usable(legacy, self.source, self.output, 'context-key'))
        self.assertFalse(check.cache_usable(legacy, self.source, self.output, 'context-key'))

    def test_historical_dependency_requires_same_dependency_key(self):
        self.assertFalse(check.historical_dependency_usable(self.record, self.source, self.output, 'changed-dependency-key'))

    def test_historical_dependency_rejects_failed_or_contextual_record(self):
        for delta in ({'exit_code': 1}, {'accepted': False}, {'context': {'schema': 2}}):
            self.assertFalse(check.historical_dependency_usable(dict(self.record, **delta), self.source, self.output, 'context-key'))

    def test_historical_dependency_rejects_changed_artifact(self):
        self.output.write_text('changed artifact')
        self.assertFalse(check.historical_dependency_usable(self.record, self.source, self.output, 'context-key'))

    def test_historical_dependency_rejects_unsafe_log(self):
        self.log.write_text("'good' depends on axioms: [sorryAx]\n")
        self.record['log_sha256'] = audit.sha(self.log)
        self.assertFalse(check.historical_dependency_usable(self.record, self.source, self.output, 'context-key'))

    def test_historical_dependency_mode_compiles_target_without_recertifying_dependency(self):
        import hashlib
        self.source.write_text('import LocalDep\ntheorem good : True := by trivial\n')
        dep = self.work / 'LocalDep.lean'; dep.write_text('theorem dep : True := by trivial\n')
        depout = self.out / 'LocalDep.olean'; depout.write_text('historical dependency artifact')
        deplog = self.log.parent / 'LocalDep.log'; deplog.write_text("'dep' depends on axioms: [propext]\n")
        record = dict(self.record, module='LocalDep', source=str(dep.relative_to(self.root)),
                      source_sha256=audit.sha(dep), olean_sha256=audit.sha(depout), log_sha256=audit.sha(deplog))
        record.pop('accepted')
        record['key'] = hashlib.sha256(json.dumps({'source':audit.sha(dep),'dependencies':{}},sort_keys=True).encode()).hexdigest()
        self.save([record])
        (self.root / 'lean-toolchain').write_text('test toolchain')
        (self.root / 'lake-manifest.json').write_text('{}')
        lean = self.root / 'lean'; lean.write_text('mock executable')
        compiled = []
        def run(cmd, **kwargs):
            compiled.append(Path(cmd[-3]).stem)
            Path(cmd[-1]).write_text('fresh mock target output')
            kwargs['stdout'].write("'good' depends on axioms: [propext]\n")
            return SimpleNamespace(returncode=0)
        with patch.object(check.sys, 'argv', ['check.py', '--historical-deps', 'LocalGood']), \
                patch.object(check.subprocess, 'check_output', side_effect=[str(lean), str(self.root / 'lib')]), \
                patch.object(check.subprocess, 'run', side_effect=run), \
                patch.object(check.shutil, 'disk_usage', return_value=SimpleNamespace(free=10*1024**3)), \
                contextlib.redirect_stdout(io.StringIO()):
            check.main()
        self.assertEqual(compiled, ['LocalGood'])
        saved = json.loads((self.here / 'checks.json').read_text())
        self.assertEqual(len(saved['checks']), 2)
        self.assertNotIn('context', saved['checks'][0])
        self.assertNotIn('accepted', saved['checks'][0])
        self.assertTrue(saved['checks'][1]['accepted'])
        self.assertEqual(saved['historical_dependency_reuse'][0]['module'], 'LocalDep')

    def test_zero_exit_with_sorry_not_recorded_as_accepted(self):
        self.output.unlink()
        (self.root / 'lean-toolchain').write_text('test toolchain')
        (self.root / 'lake-manifest.json').write_text('{}')
        lean = self.root / 'lean'; lean.write_text('mock executable')
        def run(cmd, **kwargs):
            Path(cmd[-1]).write_text('mock output')
            kwargs['stdout'].write("warning: declaration uses 'sorry'\n")
            return SimpleNamespace(returncode=0)
        with patch.object(check.sys, 'argv', ['check.py', 'LocalGood']), \
                patch.object(check.subprocess, 'check_output', side_effect=[str(lean), str(self.root / 'lib')]), \
                patch.object(check.subprocess, 'run', side_effect=run), \
                patch.object(check.shutil, 'disk_usage', return_value=SimpleNamespace(free=10*1024**3)), \
                contextlib.redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(RuntimeError, 'Failed LocalGood'): check.main()
        recorded = json.loads((self.here / 'checks.json').read_text())['checks'][-1]
        self.assertFalse(recorded['accepted'])
        self.assertNotIn('olean_sha256', recorded)
        self.assertFalse(self.output.exists())

    def test_multiple_targets_rejected_before_lake(self):
        with patch.object(check.sys, 'argv', ['check.py','LocalGood','LocalGood']), patch.object(check.subprocess, 'check_output') as proc:
            with self.assertRaisesRegex(RuntimeError, 'exactly one'):check.main()
            proc.assert_not_called()

    def test_lock_released_on_exception_and_distinct_outputs_independent(self):
        with self.assertRaisesRegex(ValueError,'fixture'):
            with check.artifact_lock(self.output):raise ValueError('fixture')
        with check.artifact_lock(self.output,blocking=False):
            with check.artifact_lock(self.out/'Other.olean',blocking=False):pass
            with self.assertRaisesRegex(RuntimeError,'Another checker'):
                with check.artifact_lock(self.output,blocking=False):pass

    def test_two_processes_compile_shared_module_once(self):
        import multiprocessing, time
        ctx=multiprocessing.get_context('fork')
        self.output.unlink()
        (self.root/'lean-toolchain').write_text('fixture')
        (self.root/'lake-manifest.json').write_text('{}')
        lean=self.root/'lean';lean.write_text('mock')
        marker=self.root/'compiles';start=ctx.Event()
        def child(record):
            check.RECORD=self.here/record
            def run(cmd,**kwargs):
                with marker.open('a') as f:f.write('compile\n')
                time.sleep(.2)
                Path(cmd[-1]).write_text('shared mock artifact')
                kwargs['stdout'].write("'good' depends on axioms: [propext]\n")
                return SimpleNamespace(returncode=0)
            with patch.object(check.sys,'argv',['check.py','LocalGood']), \
                 patch.object(check.subprocess,'check_output',side_effect=[str(lean),str(self.root/'lib')]), \
                 patch.object(check.subprocess,'run',side_effect=run), \
                 patch.object(check.shutil,'disk_usage',return_value=SimpleNamespace(free=10*1024**3)), \
                 contextlib.redirect_stdout(io.StringIO()):
                start.wait(5);check.main()
        ps=[ctx.Process(target=child,args=(r,)) for r in ['checks.json','path-primitive-checks.json']]
        for p in ps:p.start()
        start.set()
        try:
            for p in ps:p.join(8)
            self.assertEqual([p.exitcode for p in ps],[0,0])
            self.assertEqual(marker.read_text().splitlines(),['compile'])
            self.assertTrue(self.output.exists())
        finally:
            for p in ps:
                if p.is_alive():p.terminate();p.join()


if __name__ == '__main__':
    main()
