# Faltings takeover status — 2026-10-28

Owner: Codex Faltings subagent; publication target `codex/faltings-branch`.
Preserved starting branch HEAD: `55ddef5ec750c31ad7e008f553c0ad5b94b701cc`.
Authoritative latest Claude source: `origin/claude/gifted-allen-66nogn`, fetched at
`5204d7c0fbc4143e9d1b5122273ab40ec4fa80bc` (2026-10-28 21:36 UTC).
Isolated exact work checkout: `/private/tmp/arithmetic-faltings-latest`.
No external Claude/Lean compiler was active at takeover inspection.

## Corrected current frontier

The October 12 bisection documents on the preserved publication branch are
historical. The latest Claude `FRR_STATUS.md`, `FRR_PLAN_AFTER_REVIEW.md` and
`FRR_RESIDUE_DUALITY_PLAN.md` are authoritative for this takeover. They report
vertical increment and the rerouted horizontal insertion built, and identify:

1. Finite residue duality: the DVR Tate/complete-intersection algebra is now
   checked, including derived fibre primitivity. Connect the actual original
   horizontal-prime LCI presentations and residue/Jacobian frames to its
   genuine residue lattice, then prove the scalar norm for horizontal adjunction.
2. Rewire the chosen-chart residue metric through seven residue/adjunction
   modules, HorizontalQuadraticHead and the final assembly.
3. Derive hConnected from hGI and jointly validate the actual endpoint.

The user-approved latest endpoint is the line-bundle form with `omegaAdj C`
and its residue metric, for each supplied area density. Do not reinstate the
superseded chosen canonical-divisor endpoint or the abandoned Serre-trace route.
Residue duality is needed for the horizontal finite-flat LCI primes occurring
in FRR; general duality remains owned by DRR/Mumford.

## Active checks and evidence

The exact latest Tate source imports only three project-local algebra modules
(Lattice, Delta, Idempotent), plus Mathlib. They are being compiled with default
Lean limits and per-module acquisition of the common serialization lock. Local
source hashes/logs live in the isolated checkout's
`verification/faltings-takeover-20261028/` and will accompany reviewed milestones.
A conditional Tate theorem with supplied fibre primitivity is not the full
finite residue-duality result.

Initial inspection of the older incidence frontier checked several missing
prerequisites successfully, then stopped when the authoritative newer frontier
was discovered. Those limited records and the unfinished bridge authored during initial
inspection are preserved separately at
`/private/tmp/faltings-initial-incidence-inspection-20261028`. They are not
part of the active Lean library or acceptance claim.

## Integration boundary

The latest Claude branch has 215 commits beyond the common ancestor and changes
929 files. It will not be blindly merged into the preserved Faltings branch.
Source owners and dependencies must be reviewed before bringing checked proof
milestones onto `codex/faltings-branch`. Historical mtime-only build claims do not
establish a current source-bound joint build. No final RR acceptance is claimed.

## First audited milestone

The repaired `FaltingsRRResidueDualityTate` and three exact upstream prerequisites
are now selected into the ordinary `FaltingsResidueDuality` library. Four whole-file
producer checks and eleven importing recursive axiom receipts pass with default
Lean limits and only `propext`, `Classical.choice`, `Quot.sound`. See
`docs/Faltings/Takeover20261028/receipt.json`. The main theorem retains explicit
fibre primitivity hF. Deriving hF and attaching the genuine horizontal-divisor
residue lattice remain active work; no final RR claim follows.

## Complete-intersection algebra milestone

`traceDual_eq_jacobian_inv_of_completeIntersection` now passes a whole-file
producer check and nine standard-only importing axiom reports with its new
prerequisites. It constructs its difference matrix and derives hF from the
actual Artinian special fibre; no hF is supplied. Exact source hashes and scope
are in `docs/Faltings/Takeover20261028/complete-intersection-receipt.json`.
The actual horizontal-prime LCI presentation, residue/Jacobian frame,
localization/global residue-lattice comparison and determinant scalar norm are
the next genuine geometric gates. The endpoint rewiring, connectedness and
final coherent Faltings RR acceptance remain open.
