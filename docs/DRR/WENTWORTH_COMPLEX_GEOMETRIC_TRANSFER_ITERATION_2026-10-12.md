# Wentworth geometric complex-Haar transfer — source-only iteration

Date: 2026-10-12. Branch: codex/wentworth-branch.
No Lean/lake compilation, GitHub Actions, or new branch.

## Critical producer A1: canonical genuine continuation complexification

New active Lean candidates:
- WentworthHaarRealOperatorComplexification.lean
- WentworthHaarRealOperatorComplexificationReality.lean
- ComplexFibreExteriorContinuationComplexHaar.lean

For the original complex probability-Haar H and original real-valued
subspace E, the canonical extension of an actual bounded real map
B:E→E is the complex-linear map

    B_C(x) = B(Re_H x) + i B(Re_H(-i x)).

The source proposes exact pointwise L² splitting, real restriction,
uniqueness and norm ≤ 2||Re_H:H→E|| ||B||.

Specializing to the ORIGINAL compact-fibre harmonic outer
restriction E_R^(-1) gives uniform ||E_R,C^(-1)|| ≤
K := 2||Re_H|| independent of the radii. The whole complex
constant Fourier coefficient is preserved, and the constant
vector itself is fixed using the original contraction and mean law.
This remains inverse-direction OUTER continuation, not bounded
arbitrary inward harmonic extension.

## Critical producer A2: geometry-linked signed-Haar transfer

New sources:
- WentworthGeometricSignedHaarNuclearTransfer.lean
- WentworthGeometricSignedHaarTransferOperator.lean
- WentworthGeometricPhysicalCollarTransfer.lean
- WentworthGeometricSignedHaarZeroMode.lean
- WentworthGeometricTransferRankOneAdjoint.lean
- WentworthGeometricSignedHaarRankOneMass.lean

The arbitrary complex right factor in the earlier two-signed
rank-one transfer construction is replaced by the ACTUAL canonical
complex outer restriction. The physical annulus parameter is
epsilon=exp(a-b) for log radii a<b.

The resulting true complex-Haar bounded operator
  T_epsilon = sum_(n>=0) V_(epsilon,n) ∘ E_R,C^(-1)
has operator norm bounded by K*4epsilon/(1-epsilon)^3.
Each actual signed block has the literal rank-one presentation

 w_(epsilon,n) rankOne(e_(+n+1), E_R,C^(-1)* e_(+n+1))
 + w_(epsilon,n) rankOne(e_(-n-1), E_R,C^(-1)* e_(-n-1)).

The sum of the INDIVIDUAL rank-one operator norms is also
≤K*4epsilon/(1-epsilon)^3, hence O(epsilon). The output zero Fourier
coefficient of every block and the full sum is exactly zero.
These are geometrically instantiated elementary nuclear witnesses,
NOT yet a library Schatten-1 determinant or the original jump
operator relation.

## Companion complex geometric normal remainder

- ComplexFibreGeometricExteriorDtNComplexFourierCorrection.lean
- ComplexFibreGeometricExteriorDtNComplexMean.lean

Complexify the TRUE original real bounded remainder
Q_geom=Lambda_ext-|D|. Its complex extension agrees on every
original smooth real DtN graph datum, is independent of the
outer norm-estimation radius, and has zero constant Fourier
output. The distinction between bounded outer restriction
E_R,C^(-1) and bounded normal correction Q_geom,C remains explicit.

## Kernel acceptance boundary

All new sources are UNCOMPILED. No source-matched passing Lean
receipts or recursive-axiom reports exist for this chain.
The separate WentworthGeometricComplexSpectralAudit.lean file
has UNEXECUTED #print axioms requests. A static check found
the new files and their RequestProject imports with no literal
sorry/admit/axiom declarations, but this does not prove
elaboration or mathematical correctness.

## Remaining original mathematical gaps after this iteration

1. Prove the genuine COMPLEX unbounded exterior DtN operator
   domain, actual physical jump normal and complete Proposition
   3.5 identity identifying its Fourier remainder with T_epsilon.
   This is the next *first* spectral producer. A model identity
   or a definition of T_epsilon does not imply it.
2. Formal trace/Schatten-1 ideal or equivalent Fredholm/zeta
   determinant and its continuity for the ACTUAL geometric
   remainder. Prove actual Corollary 3.6 normalized limit 1/2
   including zero-mode, length and zeta scaling.
3. Genuine BFK Dirichlet determinant gluing on original cut
   surfaces, and exact shrinking Euclidean disk zeta constant.
4. ACTUAL compact separating plumbing family, normalized
   holomorphic one-forms/period matrix, prime-form and Arakelov
   metric asymptotics and physical Polyakov–Alvarez anomaly.
5. Actual delta degeneration, independent genus-one and
   Faltings/Arakelov genus-constant relation, before applying
   the already derived genus recurrence.

The earlier real H¹ original geometric DtN core is likewise
still a source-only candidate without Lean acceptance.
