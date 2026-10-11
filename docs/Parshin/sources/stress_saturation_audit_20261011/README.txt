Research sources for STRESS_SATURATION_AUDIT_2026-10-11.txt

DEGREE_TWO_PROOF.txt: exact permanent-singularity theorem and repaired jets.
CUBIC_PROOF.txt: exact degree-at-most-three obstruction and signature audit.
CUBIC_REVIEW.txt: independent adversarial review of the general obstruction.
MW_PROOF.txt: corrected arithmetic stream, cost envelope, and scope audit.
MW_REVIEW.txt: independent adversarial review, including actual seed curve.

check_degree_two.py and check_cubic.py require SymPy and print exact receipts.
replay_mw.py uses the standard library, takes --output <json>, and defaults
to the three shipped input stream files under claude_input.
The combined portable checker is scripts/check_stress_saturation_audit.py.

claude_input files are verbatim selected inputs from pinned commit
9d346bb26c89fa319dd8719ca83f623e59e6f386 on codex/parshin-branch.
PINNED_INPUTS.json records their original paths and hashes. They preserve
the claims being audited, including claims corrected by the proof files;
their archival here does not endorse them. The source branch was not merged.

These are paper proofs, exact symbolic/rational checks, and reviews.
There is no new Lean kernel receipt or complete stable/metric producer.
