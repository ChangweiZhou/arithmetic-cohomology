LOCAL IUT WORKER MONITOR

Start from the project root:
  python3 verification/source-faithful-restart/monitor/server.py --port 8765

Open the printed loopback URL. The dashboard reads worker status, evidence
and artifact timestamps every two seconds while open. Pause/resume and
manual refresh are available. No third-party packages or remote services.

Current assignments
  Worker1: original Theta-output family and determinants (hull-quotient).
  Worker2: original q marking through log shifts (shifts-she).
  Worker3: archimedean/all-place assembly (volume-comparison).
  Worker4: root coordinator/end-to-end integration (descent-ipl).
  The old descent worker is not a separate active agent.

Status meaning
  Worker-reported states come from each worker directory's status.json.
  If absent or mid-write, an explicitly labelled coordinator snapshot is
  used. Reports older than ten minutes are marked stale. Server connection
  freshness and worker report freshness are separate.
  "Pass completed" means the worker's bounded assignment ended, not that
  an arithmetic critical-path step or Corollary3.12 is proved.
  Declaration counts come from recorded audit JSON, never inferred from
  log files. Current source hashes are compared when the record supplies
  supported bindings. Unknown bindings and changed files are labelled.
  The top-level Corollary3.12 state remains unverified; successful helper
  audits never automatically change it to proved.

Worker reporting
  Write workers/<worker>/status.json at meaningful milestones and at finish:
    state: running, completed, needs_input, or queued
    phase: current activity
    summary: latest substantive finding
    remaining: exact remaining mathematical or formalization obligation
    updated_at: ISO8601 UTC
  Prefer atomic replacement. No artificial heartbeat is used.

Check:
  cd verification/source-faithful-restart/monitor
  python3 -m unittest -v test_server.py
  node --check app.js

The server binds only to127.0.0.1 and serves the dashboard plus allowlisted
text artifacts inside the four worker directories. It does not execute
builds, modify proofs, or expose the rest of the workspace.

Automatic recovery
  Thread heartbeat iut-worker-health-and-recovery checks actual agent runtime
  every2minutes while the app/computer are running. See WORKER_RECOVERY.txt.
  It retries transient failures from saved state at most twice per incident.
  worker-health.json records actual observations and incidents; no fake
  source-file heartbeat is used. A failed runtime overrides an old Running
  report. An observation more than6minutes old yields Unknown for active
  reports. A completed worker turn does not certify its proof assignment.

CURRENT GATE A RESTART (2026-10-25)
  Worker1 hull-quotient: /root/gate_a_geometry — actual finite theta cover / TempObj.
  Worker2 shifts-she: /root/gate_a_actions — source action pair / canonical E.
  Worker3 volume-comparison: /root/gate_a_evaluation — SAME E native hJoint.
  Worker4 descent-ipl: /root — integration, source fidelity, one-compiler queue.
The heartbeat is active every two minutes. Runtime observations are separate from progress
reports and compiler visibility; expired observations display Unknown. Scalar theta/algebra
lemmas and the existing conditional assembly are checked; Gate A is still open.
