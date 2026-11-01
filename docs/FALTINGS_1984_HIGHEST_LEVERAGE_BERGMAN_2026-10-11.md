# Faltings 1984 Theorem 1(iii) — highest-leverage geometric producer (2026-10-11)

**Branch:** `codex/faltings-branch`, without merging to `main`.
**Primary source:** Faltings, *Calculus on arithmetic surfaces* (1984),
printed §3 pp.392–397, especially the canonical genus-g probability area
and Green normalization and the theta descent of Theorem 1.

This is a source-bound proof ledger, NOT an announcement that Theorem 1(iii)
has passed the Lean kernel.

## Why this target, and not another determinant-isometry wrapper

The current branch already has these independent producers:

- `DRR.Divisor.arithmeticInsertion`: ACTUAL integral cohomological
  insertion map, with full H¹/torsion; never replace it by a synthetic
  rank-one scalar map.
- `Theorem1ActualInsertionScalarDefect`: the exact computed coordinate
  scalar of the above map after scalar extension.
- `ComplexFibreIntegratedCohomologyDeterminantMetric`: the ACTUAL,
  basis-independent H⁰/H¹ integrated determinant metric.
- `Theorem1ActualAnalyticSerreGaga`: produces H¹ GAGA from a genuine
  oriented analytic Serre pairing, but still requires geometric
  dual-H⁰ identification, algebraic pairing, trace naturality and H⁰
  algebraization.
- `ComplexFibreGreenReciprocity` and
  `ComplexFibreMultiplicativeGreen`: actual original smooth-area Green
  reciprocity and logarithmic regular part, though the area is an
  arbitrary constructed positive smooth density A, NOT YET the
  holomorphic genus-g canonical Arakelov probability area.
- `Theorem1OriginalGreenFrameInsertion`: inserted numeric Green
  recurrence and framed norms; not independently the DRR map's isometry.

Thus a major shared geometrical missing producer is the canonical
Bergman metric and the identification of the original omegaAdj
evaluation with a canonical (1,0)-differential, in the same area
normalization as Faltings.

## Actual mathematical progress from independent original H⁰ data

New module:
`RequestProject/Faltings/Calculus/Theorem1CanonicalBergmanEvaluation.lean`.

All functions are of the ACTUAL
`ComplexFibreIntegratedH0(X,sigma,omegaAdj(C),P,A,H)`
with its integrated original L² inner product and the existing
`complexFibreOmegaH0Eval C sigma hSmooth P A H i z`.
This evaluation is a real previously constructed analytic/cohomological
linear map on the original `omegaAdj` line, not a user-supplied test
functional. The arbitrary P,A,H still enter the original metric,
and that dependence is NOT eliminated by these lemmas.

The new declarations deduce:

1. `complexFibreOmegaH0EvalContinuous`: the functional is continuous
   because actual H⁰ is finite-dimensional over ℂ.
2. `complexFibreOmegaH0EvalRiesz`: the unique Riesz vector u_z
   of this true evaluation map, via the pinned Mathlib
   `InnerProductSpace.toDual` equivalence.
3. `complexFibreOmegaH0Eval_parseval`:
      sum_j |ev_z(b_j)|² = ||ev_z||_{op}²
   for any ON basis of the original space. The former is the old
   local `ComplexFibreOmegaH0DiagonalDensity` numerator. Hence the
   diagonal and its divided-by-g version are independent of the ON
   basis, and positivity is derived if actual evaluation is nonzero.
4. `rieszLeastNormLift` is a genuine explicit least-norm interpolator:
      s_t = (t / ||u_z||²) u_z,
      ev_z(s_t)=t, ||s_t||=|t|/||ev_z||_{op}.
   Cauchy-Schwarz proves it is minimal among ALL original H⁰ vectors
   with the same prescribed point value. The specialized source uses
   the ACTUAL omega evaluation and original integrated L² norm; no
   quotient-line metric is postulated.
5. `complexFibreOmegaH0BergmanKernel`: the whole two-point kernel
      K(z,w)=sum_j ev_z(b_j) conj(ev_w(b_j))
   satisfies
      K(z,w)=<u_z,u_w>
   by the pinned ON-basis resolution of the identity. Thus it is ON
   basis independent, Hermitian, with diagonal
      K(z,z)=||ev_z||_{op}².
   This two-point version is the source for curvature and
   canonical-area construction, not just a scalar basis-independence
   observation.

These facts do NOT assume the final Hermitian determinant insertion
isometry, canonical area or a Green comparison. The ON basis enters
only the displayed formulas and disappears from the operator-norm
and Riesz statements.

## Exact mathematical gluing frontier

**A. Intrinsic differential evaluation and normalized area.**
The complexified algebraic `omegaAdj C` must be identified on the
actual smooth generic fibre with the analytified cotangent/Kähler line
using the already checked main-branch projective affine Kähler chart
isomorphisms. In original Kähler coordinates z, prove evaluation of a
differential s is the coefficient of dz in the genuine local cotangent
frame, and identify the integrated H⁰ inner product with
  (i/2) ∫ s∧bar(t).
This Hodge pairing must become independent of arbitrary auxiliary
H and A. The area from an orthonormal genus-g basis is then exactly
  mu_can = (i/(2g)) sum_{j=1}^g omega_j∧bar(omega_j),
with total mass 1. The current module proves only basis
independence WITH FIXED original A,H; do not overstate.

**B. Original canonical positivity.**
Prove the actual canonical sheaf has no basepoint when g≥1.
Equivalently, its true point-evaluation map is nonzero at every p.
This follows classically from Riemann–Roch and the fact that a
positive-genus curve admits no rational function with one simple
pole. It is not yet instantiated on the geometric cohomology,
and is NOT a theorem of our new positivity conditional.

**C. Original Green/determinant comparison.**
Build the Green kernel from the canonical area in (A), not from a
fresh arbitrary area; identify its diagonal residue with the
actual quotient fibre `O(D)|_P` metric (including repetitions).
Attach the analytic GAGA comparison to precisely the integral
`DRR.Divisor.arithmeticInsertion` map and compute its genuine
independent determinant norm defect. The Riesz interpolation result
fixes the H⁰ evaluation component; the H¹/analytic torsion or
Faltings theta normalization must supply the complementary factor.
Conclude exact isometry only after verifying that the total scalar
defect is ONE, including all 2π and volume constants.

**D. Presentation independence/theta descent.**
Use the actual theta divisor and Abel–Jacobi pullback, the original
Green ddbar formula, and the original intrinsic normalized area to
show the constructed determinant metric descends to metrized line
bundles. Numerical Green symmetry alone does not prove this.
The existing `Theorem1ThetaCurvatureAlgebra` provides only the
pointwise finite-sum coefficient identity, NOT the geometric Chern
form equality.

**Do not manufacture abstract line metrics or infer full Theorem
1(iii) from a norm transported along one chosen algebraic insertion.**

## Acceptance status and verification

Sources pushed on the same branch:
- `d5cf170` original evaluation Riesz/Parseval/diagonal basis invariance;
- `d286329` original minimum-norm interpolation;
- `2f81cf2` original two-point Hermitian Bergman kernel.

Focused audit:
`RequestProject/Verification/FaltingsTheorem1BergmanEvaluationAudit.lean`
(`21d390b`, updated `4f684f7`). It prints axioms for all
new producer lemmas and contains no declared new axiom.

**CURRENT STATUS: source-only, NOT compiled.**
The interactive session has GitHub file access but no local `lean`
or `lake` binary; GitHub Actions were not run. The acceptance bar
is exact-file Lean 4.28, no `sorryAx`, and standard
`propext`/`Classical.choice`/`Quot.sound` only.

Targeted job (limit each to 280 seconds):

```bash
timeout 280s lake env lean RequestProject/Faltings/Calculus/Theorem1CanonicalBergmanEvaluation.lean
timeout 280s lake env lean RequestProject/Verification/FaltingsTheorem1BergmanEvaluationAudit.lean
```

Other agents should reuse these producer declarations only after that
focused compiler check; avoid duplicating their analytic Riesz/Parseval
construction or taking arbitrary A,H for the canonical area.
