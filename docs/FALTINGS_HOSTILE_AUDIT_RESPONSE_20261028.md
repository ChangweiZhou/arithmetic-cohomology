# Active Faltings hostile-audit response — 2026-10-28

Scope: the two supplied source audits, active original arithmetic-surface
Faltings–Riemann–Roch only. IUT/Muse are excluded by the user. This is a
source-adequacy response and proof acceptance ledger, not a final RR claim.

## Obsolete Jacobian criticism: actual producer exists

Published a1b22eb94, `rr/FaltingsRRActualResidueCotangent.lean:194`,
`actualHorizontalRationalResidueJacobian_ne_zero`, proves nonvanishing of the
SAME original signed Cartier-lift Jacobian in the actual horizontal generic
field. The declaration takes original C/E, actual nonempty affine chart and
frame/atlas containment. It takes no hJ, assumed nondegeneracy or duality input.
Its proof uses original quotient kernel, cotangent exactness, separability and
localization. The old conditional cancellation lemma remains an algebraic
helper; unconditional cancellation/injectivity use the new producer.
Thirty-eight standard-only importing reports bind the source in
`docs/Faltings/Takeover20261028/residue-cotangent/receipt.json`.

Published fedd8f88c additionally produces a nonzero-J original chart at EVERY
E point (`actualHorizontalResidue_exists_nonzeroJacobianChart`) and actual
finite/projective native H0 of omegaAdj(E)|E (`actualHorizontalResidueH0_finite`,
`..._projective`), not a replacement cohomology model. The 51-report receipt is
`docs/Faltings/Takeover20261028/residue-h0/receipt.json`.

## Active remediation: SAME geometric lattice, not abstract isomorphism

The new `rr/FaltingsRRActualResidueGlobalLattice.lean` constructs the actual
Γ(E,O)-linear coefficient/J map after genuine geometric restriction, embeds the
literal native H0 through its checked H0/sections equivalence, and defines the
lattice as that map's literal range. It proves injectivity, finite generation
and full K-span in the SAME original K⊗Γ(E,O) generic field. Its chart remains
explicit. It does not assume or claim chart independence, trace-dual equality
or the determinant norm identity. Producer/audit evidence accompanies this
milestone in `docs/Faltings/Takeover20261028/residue-global/`.

First remaining producer: match this SAME coefficient/J lattice to the actual
trace-dual lattice after valid local principal-open calculations and descent,
at least in determinant norm. A principal E-open B_s need not be finite over
the arithmetic DVR. The finite square-CI Tate theorem cannot be applied to it
under a false finiteness assumption. A single global standard chart is also
invalid over finite residue fields. These are explicit mathematical gates.
Then prove minimal span{c′}·DB·DW=1 (or sufficient norm), fixing the SAME scalar,
lattices and canonical map used by the Archimedean comparison.

## Required coordinate and same-map norm tests

For two ACTUAL local coordinates at the same original complex point, including
the hostile test z′=a z (a≠0), prove the differential coefficient transformation
by a⁻¹, the exact dualizing/residue-frame Jacobian factor, and the corresponding
Green regularization covariance. If claiming an intrinsic norm, prove the two
resulting point norms agree. Compare the independently defined determinant
norm through this SAME normalized geometric map. Frame independence for an
arbitrary linear map does not fix its scalar: replacing f by 2f is a distinct
map and changes its norm defect.

Reviewed Claude source 5204d7c0f, `rr/FaltingsRRResidueMetric.lean`, explicitly
states “Chart independence is NOT asserted here” and uses Classical.choice
for `actualRRResidueChosenChart`. Such a choice constructs intermediate data;
it does not prove the canonical metric. Partial same-coordinate refinement or
basis covariance does not discharge the full coordinate-change acceptance test.
The original intrinsic FRR goal is preserved. A chosen-data numerical identity
is intermediate only and cannot count as completion; the required covariance
or intrinsic identification through the actual canonical map remains open.

## Separate geometric, integral and metric obligations

The checked Jorgenson `omegaAdjKaehlerIso` is a genuine complex-fibre sheaf
isomorphism. It is neither integral derived duality nor a trace/metric isometry.
The sibling's same-map raw-frame normalization is the appropriate reusable
input to e(β)=dt/J; its geometric scalar must be derived, not supplied.
The actual residue/trace pairing, determinant norm and Archimedean isometry
remain separate open producers. Only after these gates close may the seven
original consumers, quadratic head, connectedness and intrinsic final
`actualFaltingsRiemannRoch` be accepted on their full coherent source closure.
