# Faltings–Riemann–Roch critical path — 2026-10-28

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

## Exact final consumer and shortest remaining chain

The target is `rr/FaltingsRRActualFinalAssembly03.lean::actualFaltingsRiemannRoch`,
restated in the user-approved line-bundle form
`χ(D) = (D·D − κ_ω(D))/2 + χ(0)`, with `ω = omegaAdj C` carrying the chosen-chart
residue metric, for every supplied area density including genus zero.

1. **Checked:** finite-CI Tate duality without supplied hF (published 576716055).
2. **Checked:** the original horizontal coordinate order and its actual local
   arithmetic orders: injective original maps/equivalences, finite modules,
   generic spans, fraction field and genuine DVR at nonzero primes. Eleven
   source producers and ten standard-only importing reports pass in both work
   environments; exact evidence is in `geometric-order/receipt.json`.
3. **Checked local input:** actual original principal LCI charts exist at every
   divisor point, with produced Cartier frame/equation, weak regularity, actual
   composite kernel and expected length. Seventy source producers and three
   standard-only importing reports pass; see `lci-residue-chart/receipt.json`.
   **Open next producer:** actual local square polynomial presentation and Jacobian
   residue frame on the genuine `omegaAdj(E)|E`; identify its actual H⁰ lattice
   with the trace dual. Existing original native-ideal basis/span donors are
   reused; no extra localization or generic duality framework is planned.
4. **Open finite consumer:** derive `span{c′}·DB·DW = 1` (or its norm), together
   with the actual archimedean residue-pairing comparison, as consumed by
   `actualRRHorizontalConstant_canonical_restriction`.
5. **Open assembly:** rewire the seven original residue/adjunction consumers,
   HorizontalQuadraticHead and the line-bundle final assembly; prove hConnected
   from hGI and validate the coherent original dependency union.

No global/general duality, old incidence, Serre-trace, canonical-Weil/UFD,
Arakelov-admissibility, Bergman or GAGA work is included in this active lane.

## Actual residue-line normalization

Checked genuine frames now cover the original `omegaAdj(E)|E`, via the actual
`E.ι` pullback of omegaAdj tensored with the actual Cartier ideal inverse.
The original three-factor tensor coordinate and the SAME Cartier-generator
inverse pairing equal to one are proved, with six standard-only importing
reports in both environments. See `residue-frame/receipt.json`.
The signed Jacobian division and trace-dual lattice equality remain open.

The old `FRR_RESIDUE_DUALITY_PLAN.md` global-presentation shortcut is not accepted:
a finite special-fibre support need not lie in one standard coordinate chart
or one original atlas chart. Over a finite residue field it can meet every
coordinate hyperplane. No such chart existence is assumed. The next comparison
must descend justified local Jacobian/lattice calculations (or prove a valid
semilocal affine construction). The approved line-bundle final endpoint is unchanged.

## Actual signed Jacobian and original rational coefficients

The original function field is canonically identified with the same generic
K-tensor field used by the trace order. Actual residue-line frame coefficients
are faithful, commute with restriction, and preserve the original tensor scalar
inclusion. The SAME original Cartier section produces a native ideal basis,
principal equation, regularity and actual ambient lift. Its signed Jacobian is
lift-independent and equals the signed determinant in the actual ambient
Kähler basis. A concrete local coefficient/J formula is constructed; its
cancellation theorem retains explicit nonzero-Jacobian hJ. Twenty-eight named
recursive importing audits pass in both environments. See
`residue-jacobian/receipt.json` for current source hashes and exact scope.

The next actual arithmetic-surface producer is local nonvanishing and the
residue/trace-dual lattice norm comparison. A global residue map, its full overlap
independence, a global standard arithmetic chart, and general duality are not
required if local determinant norms close the approved minimal product identity.
Existing function-field and differential theorems are preferred to new algebra
frameworks. No arbitrary-base or generic-case theorem is an endpoint.

Resource precision: default-limit statements concern new producer and audit
commands and new proofs. Some preserved upstream dependency sources carry
pre-existing scoped resource options, inventoried in the current receipt;
none were increased. The narrow Jacobian adaptation avoids eight divergent
legacy source owners, including duplicate LCIAtlas declarations, without any
publication RequestProject owner migration.

## Actual Jacobian nonvanishing — checked

`actualHorizontalRationalResidueJacobian_ne_zero` is now a genuine producer on
original arithmetic C/E objects: the SAME Cartier lift's exact composite LCI
kernel and length, original arithmetic scalar diagram, fraction-field theorem,
separability and standard differential exactness force the actual signed
Jacobian determinant to be nonzero. No hJ/nondegeneracy/duality premise is
supplied. Actual local residue coefficient cancellation and injectivity follow
without hJ. Thirty-eight importing recursive reports pass in both environments;
exact current hashes, no-hJ signature and inherited-resource inventory are in
`residue-cotangent/receipt.json` and its logs.

The next finite gate is the SAME actual residue-lattice/trace-dual determinant
norm, followed by the approved minimal scalar product/norm and Archimedean
pairing. It is not a general duality endpoint. Bidirectional reuse is active:
checked CartierLineH0FiniteCore/H0LinearSectionsCore/native determinant data
will supply the actual omegaAdj(E)|E H0/lattice; Deligne Norm/NormVirtual and
Mumford normalized tensor adjunction/fixed-reference transport will supply
norm and base-change bookkeeping wherever exact objects/hypotheses match.
The still-unproved final Deligne canonical theorem is never a premise.
