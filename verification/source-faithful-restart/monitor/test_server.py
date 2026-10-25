"""Checks for live updates, incomplete evidence, hash freshness and file scope."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from datetime import datetime, timedelta, timezone

from server import Monitor, audit_summary


class MonitorTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.workers = self.root / "workers"
        self.folder = self.workers / "hull-quotient"
        self.folder.mkdir(parents=True)
        self.seed = self.root / "seed.json"
        self.seed.write_text(json.dumps({"hull-quotient": {"state": "running", "summary": "Snapshot"}}))
        self.monitor = Monitor(self.workers, self.seed)

    def test_live_owned_compiler_overrides_old_progress_without_freshening_report(self):
        stamp=(datetime.now(timezone.utc)-timedelta(hours=1)).isoformat()
        r=self.root/'runtime';r.mkdir();(r/'hull-quotient.json').write_text(json.dumps({'updated_at':stamp,'state':'checking','runner_pid':42,'phase':'Old'}))
        compiler={'active':True,'module':'Live','jobs':[{'parent_pid':42,'module':'Live'}]}
        data={'runtime_checked_at':stamp,'workers':[{'id':'hull-quotient'}]}
        with patch.object(Monitor,'compiler_state',return_value=compiler),patch.object(Monitor,'current_evidence',return_value={'components':[]}):
            w=self.monitor.current_snapshot(data)['workers'][0]
        self.assertEqual(w['state'],'running');self.assertEqual(w['updated_at'],stamp)
        self.assertEqual(w['phase'],'Checking Live')

    def test_reported_check_without_process_is_unknown(self):
        r=self.root/'runtime';r.mkdir();(r/'hull-quotient.json').write_text(json.dumps({'updated_at':datetime.now(timezone.utc).isoformat(),'state':'checking','runner_pid':42}))
        data={'workers':[{'id':'hull-quotient'}]}
        with patch.object(Monitor,'compiler_state',return_value={'active':False,'jobs':[]}),patch.object(Monitor,'current_evidence',return_value={'components':[]}):
            self.assertEqual(self.monitor.current_snapshot(data)['workers'][0]['state'],'unknown')

    def test_current_stale_runtime_is_not_active(self):
        checked = (datetime.now(timezone.utc) - timedelta(minutes=11)).isoformat()
        data = {"runtime_checked_at": checked, "workers": [{"id":"hull-quotient", "runtime_state":"running"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active":False}), patch.object(Monitor, 'current_evidence', return_value={"components":[]}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['state'], 'unknown')
        self.assertEqual(result['proof_status'], 'unverified')

    def test_current_agent_observation_overrides_stale_report(self):
        self.health("running")
        data = {"workers": [{"id": "hull-quotient"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active": False}), patch.object(Monitor, 'current_evidence', return_value={"components": []}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['state'], 'running')
        self.assertTrue(result['health']['enabled'])

    def test_current_error_observation_overrides_running_report(self):
        self.health("errored")
        data = {"runtime_checked_at": datetime.now(timezone.utc).isoformat(), "workers": [{"id": "hull-quotient", "runtime_state": "running"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active": False}), patch.object(Monitor, 'current_evidence', return_value={"components": []}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['state'], 'needs_input')
        self.assertEqual(result['workers'][0]['runtime']['runtime_state'], 'errored')

    def test_current_overdue_observation_is_unknown(self):
        self.health("running", age_minutes=7)
        data = {"workers": [{"id": "hull-quotient"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active": False}), patch.object(Monitor, 'current_evidence', return_value={"components": []}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['state'], 'unknown')

    def test_current_reads_worker_status_file(self):
        self.health("running")
        (self.folder / 'status.json').write_text(json.dumps({'state': 'running', 'phase': 'Actual source proof', 'updated_at': datetime.now(timezone.utc).isoformat()}))
        data = {"workers": [{"id": "hull-quotient"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active": False}), patch.object(Monitor, 'current_evidence', return_value={"components": []}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['phase'], 'Actual source proof')

    def test_current_completed_draft_does_not_become_active(self):
        data = {"runtime_checked_at":datetime.now(timezone.utc).isoformat(), "workers":[{"id":"hull-quotient", "runtime_state":"completed"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active":True,"module":"Elsewhere"}), patch.object(Monitor, 'current_evidence', return_value={"components":[]}):
            result = self.monitor.current_snapshot(data)
        self.assertEqual(result['workers'][0]['state'], 'completed')

    def test_current_verifier_uses_actual_compiler_visibility(self):
        data = {"runtime_checked_at":datetime.now(timezone.utc).isoformat(), "workers":[{"id":"descent-ipl", "runtime_state":"running"}]}
        with patch.object(Monitor, 'compiler_state', return_value={"active":False,"visibility":"unavailable"}), patch.object(Monitor, 'current_evidence', return_value={"components":[]}):
            self.assertEqual(self.monitor.current_snapshot(data)['workers'][0]['state'], 'unknown')
        with patch.object(Monitor, 'compiler_state', return_value={"active":True,"module":"LocalActual"}), patch.object(Monitor, 'current_evidence', return_value={"components":[]}):
            result = self.monitor.current_snapshot(data)
            self.assertEqual(result['workers'][0]['state'], 'running')
            self.assertIn('LocalActual', result['workers'][0]['phase'])

    def test_reports_are_live_and_completion_does_not_prove_corollary(self):
        self.assertEqual(self.monitor.snapshot()["workers"][0]["state"], "running")
        (self.folder / "status.json").write_text(json.dumps({"state": "completed", "summary": "New result"}))
        updated = self.monitor.snapshot()
        self.assertEqual(updated["workers"][0]["summary"], "New result")
        self.assertEqual(updated["workers"][0]["status_source"], "worker report")
        self.assertEqual(updated["proof_status"], "unverified")

    def test_partial_status_write_falls_back_explicitly(self):
        (self.folder / "status.json").write_text('{"state":')
        worker = self.monitor.snapshot()["workers"][0]
        self.assertEqual(worker["summary"], "Snapshot")
        self.assertTrue(worker["status_read_error"])

    def test_working_log_is_not_an_audit(self):
        (self.folder / "Example.log").write_text("")
        self.assertIsNone(audit_summary(self.folder))

    def test_source_change_invalidates_audit_binding(self):
        source = self.folder / "Example.lean"
        source.write_text("example : True := trivial\n")
        record = {"status": "pass", "named_declarations_audited": 1,
                  "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
        (self.folder / "verification-result.json").write_text(json.dumps(record))
        self.assertTrue(audit_summary(self.folder)["sources_match"])
        source.write_text("-- Changed after verification\nexample : True := trivial\n")
        self.assertFalse(audit_summary(self.folder)["sources_match"])

    def test_module_audit_schema_checks_all_bound_sources(self):
        source = self.folder / "Example.lean"
        audit = self.folder / "Audit.lean"
        source.write_text("example : True := trivial\n")
        audit.write_text("import Example\n")
        def row(path):
            return {"module": path.stem, "returncode": 0,
                    "source_sha256": hashlib.sha256(path.read_bytes()).hexdigest()}
        record = {"audited_declarations": 1, "modules": [row(source)], "audit": row(audit)}
        (self.folder / "verification-result.json").write_text(json.dumps(record))
        result = audit_summary(self.folder)
        self.assertTrue(result["recorded_pass"])
        self.assertTrue(result["sources_match"])
        audit.write_text("-- Audit changed\n")
        self.assertFalse(audit_summary(self.folder)["sources_match"])

    def test_artifacts_cannot_escape_worker_directory(self):
        (self.folder / "Report.txt").write_text("Finding")
        self.assertIsNotNone(self.monitor.artifact("hull-quotient", "Report.txt"))
        self.assertIsNone(self.monitor.artifact("hull-quotient", "../../seed.json"))
        self.assertIsNone(self.monitor.artifact("unknown-worker", "Report.txt"))
        (self.folder / "page.html").write_text("<script>alert(1)</script>")
        self.assertIsNone(self.monitor.artifact("hull-quotient", "page.html"))

    def test_coordinator_audit_respects_explicit_sibling_worker_source(self):
        sibling = self.workers / "shifts-she"
        sibling.mkdir()
        source = sibling / "NativeLog.lean"
        source.write_text("example : True := trivial\n")
        record = {"status": "pass", "named_declarations_audited": 1,
                  "records": [{"module": "NativeLog", "source": str(source),
                    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}]}
        (self.folder / "verification-result.json").write_text(json.dumps(record))
        self.assertTrue(audit_summary(self.folder)["sources_match"])

    def test_explicit_audit_source_outside_workers_is_rejected(self):
        source = self.root / "Outside.lean"
        source.write_text("example : True := trivial\n")
        record = {"status": "pass", "named_declarations_audited": 1,
                  "records": [{"module": "Outside", "source": str(source),
                    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}]}
        (self.folder / "verification-result.json").write_text(json.dumps(record))
        self.assertFalse(audit_summary(self.folder)["sources_match"])

    def health(self, state, age_minutes=0):
        checked = (datetime.now(timezone.utc) - timedelta(minutes=age_minutes)).isoformat()
        (self.root / "worker-health.json").write_text(json.dumps({
            "enabled": True, "checked_at": checked,
            "workers": {"hull-quotient": {"runtime_state": state,
                "reason": "Selected model is at capacity" if state == "errored" else "Observed"}}}))

    def test_runtime_error_overrides_old_running_report(self):
        self.health("errored")
        worker = self.monitor.snapshot()["workers"][0]
        self.assertEqual(worker["state"], "needs_input")
        self.assertIn("capacity", worker["phase"])
        self.assertEqual(self.monitor.snapshot()["proof_status"], "unverified")

    def test_overdue_health_cannot_claim_running(self):
        self.health("running", age_minutes=7)
        snapshot = self.monitor.snapshot()
        self.assertTrue(snapshot["health"]["overdue"])
        self.assertEqual(snapshot["workers"][0]["state"], "unknown")

    def test_retry_is_pending_not_healthy_running(self):
        self.health("retrying")
        self.assertEqual(self.monitor.snapshot()["workers"][0]["state"], "queued")

    def test_live_runtime_does_not_relabel_completed_component(self):
        (self.folder / "status.json").write_text(json.dumps({"state": "completed"}))
        self.health("running")
        self.assertEqual(self.monitor.snapshot()["workers"][0]["state"], "completed")

    def test_finished_runtime_requires_assignment_review(self):
        self.health("completed")
        worker = self.monitor.snapshot()["workers"][0]
        self.assertEqual(worker["state"], "unknown")
        self.assertIn("review", worker["phase"])


if __name__ == "__main__":
    unittest.main()
