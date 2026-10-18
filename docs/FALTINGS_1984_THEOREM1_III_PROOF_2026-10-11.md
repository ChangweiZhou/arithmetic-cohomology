# Faltings 1984 Theorem 1(iii) — proof and formalization audit

Source: G. Faltings, *Calculus on arithmetic surfaces* (1984),
printed pp. 393–397, specifically Theorem 1 on p.395 and its proof
on pp.396–397. This document deliberately distinguishes the
**classical paper-level mathematical proof** from what the current
Lean repository actually certifies.

Working branch: `codex/faltings-branch`; no merge to `main`.
The algebraic determinant insertion is the actual existing
`ArithCoh.DRR.Divisor.arithmeticInsertion` defined in
`RequestProject/DRR/Divisor/CurveInsertionMaps.lean`.
The target theorem is the isometry of that map after the correct
analytic determinant line metric and the canonical Green point-fibre
metric are identified—not an abstract existence of two transported
norms for one unrelated linear map.

## 1. Precise mathematical statement

For a compact connected Riemann surface X of genus g>0 and divisor
D, write `D' = D-P` and
`lambda(D)=det H⁰(X,O(D)) ⊗ (det H¹(X,O(D)))^{-1}`.
The exact sequence

    0 -> O(D') -> O(D) -> O(D)|_P -> 0

induces the canonical determinant isomorphism

    I_{D,P}: lambda(D') ⊗ O(D)|_P  ≃  lambda(D).

Theorem 1 produces admissible Hermitian metrics on all of these lines,
independent of divisor presentation and compatible with isometric
isomorphisms of underlying line bundles. Part (iii) asserts that
`I_{D,P}` is an **isometry**, with the original Green/residue
metric on `O(D)|_P`.

## 2. Classical construction: local isometry and path independence

Fix one positive norm on `lambda(O_X)`. For a divisor written as a
sequence of added/subtracted points, use each CANONICAL determinant
isomorphism `I_{D,P}` and the independently normalized Green point
fibre `O(D)|_P` to transport that norm, recursively, to `lambda(D)`.

This is Faltings's actual existence construction, not a transported
replacement for a pre-existing analytical determinant norm. The
essential issue is whether the recursively defined norm is
independent of the ordered presentation of D.

For an insertion at P followed by Q, and the opposite order, the
determinant functor's two-step exact-sequence/filtration square
agrees after the usual interchange of the quotient lines. Any graded
determinant sign is ±1, hence has norm one. The two point-fibre norm
transitions differ by the ratio G(P,Q)/G(Q,P); since the canonical
Green kernel satisfies G(P,Q)=G(Q,P), the two propagated norms agree.
When P=Q, one uses the residue/tangent metric on O(P)|_P,
NOT log G(P,P), which is singular; the same local residue
normalization applies on both paths.

Adjacent swaps and cancellation of inverse insertions therefore
give a single norm on lambda(O(D)) for any chosen *divisor
presentation*. The already existing
`RepeatedPointGreenMetric`, `DiagonalFrameCovariance`,
`DeterminantFrameReverse` and
`DeterminantFrameUniquenessReverse` provide only numerical/framed
versions of this recursion; a coherence theorem for the ACTUAL
two-step DRR insertion maps is not yet in the repository.

## 3. Why the construction DESCENDS to metrized line bundles

The preceding recursion alone is NOT the proof of Theorem 1 for a
line bundle with different divisor presentations. Faltings reduces
any bundle isometry to the case of equal degree g-1 by insertion.
Choose an effective E of degree r+g-1, with r large, so that the
divisors in question are E-(P₁+⋯+Pᵣ).

On X^r, the determinant lines
`lambda(E-P₁-⋯-Pᵣ)` form a holomorphic line N. Let

    φ:X^r -> Pic^{g-1}(X),
    φ(P₁,...,Pᵣ) = O(E-P₁-⋯-Pᵣ).

As Faltings explains on p.396, the usual determinant/theta
identification is the HOLomorphic line isomorphism

    N ≃ φ^* O(-Θ),

where Θ is the effective theta divisor on Pic^{g-1}(X).

The norm constructed by point insertion is identified through

    lambda(E-ΣP_k)
       ≃ lambda(E) ⊗ ⊗_k O(E)|_{P_k}^{-1}

with its product Green factor `∏_{k<l}G(P_k,P_l)`
(Faltings p.397). Repeated points use the smooth regular part.

Let ω₁,...,ω_g be the orthonormal holomorphic one-forms chosen
to define the canonical probability measure. From the canonical
curvature of O(E) (degree r+g-1) and Faltings's TWO-POINT
Green ddbar identity, the Chern curvature calculated on X^r
simplifies to

    curv_N =
      Σ_{j=1}^g (Σ_k p_k^* ω_j) ∧ overline(Σ_l p_l^* ω_j).

This equals φ^* curv_{O(-Θ)} for the standard invariant
metric on the theta line. The crucial FINITE-SUM cancellation
(the last algebraic step of printed p.397) is the following,
where r is the number of points:

    A = Σ_k a_k b_k;   T = (Σ_k a_k)(Σ_l b_l),

    Σ_{k,l}(a_k-a_l)(b_k-b_l) = 2r A - 2T,

    [(r+g-1)/g + (r-1)(g-1)/g]A
       - (1/2) Σ_{k,l}(a_k-a_l)(b_k-b_l) = T.

The diagonal coefficient in square brackets is EXACTLY r.
This is NOT an assumed equality. Its field-valued algebraic
proof is committed as
`RequestProject/Faltings/Calculus/Theorem1ThetaCurvatureAlgebra.lean`
(theorems `greenTheta_pairDifference_doubleSum`,
`greenTheta_diagonal_coefficient`,
`theorem1_theta_curvature_algebra`).
It works over ANY characteristic-zero field, including ℂ.
The actual Green ddbar differential-form formula and
the theta Chern-form identification are NOT thereby formalized.

Once both actual curvature forms are identified, their ratio is
a positive smooth function of zero ∂∂bar on the compact connected
manifold X^r; its logarithm is constant. After calibrating at one
basepoint, the insertion norm is the pullback of the theta metric.
In particular it is independent of which divisor represents an
isometrically given admissible bundle. This supplies property (i)
of Faltings Theorem 1 at the paper level. The argument uses the
geometric theta pullback itself, not merely abstract equal
cohomology dimensions.

For an admissible constant rescaling a>0, scale the determinant
norm by a^χ(D), with χ(D)=deg(D)+1-g by classical curve
Riemann–Roch. Since χ(D+P)=χ(D)+1, this is compatible with
the point-fibre scaling and proves property (ii).

Thus (iii) follows from the recursively defined, globally descended
metric, and existence and uniqueness up to ONE global scalar
follow from the recursion and theta descent. This is Faltings's
classical proof on pp.395–397, not yet a Lean certificate.

## 4. Actual Lean proof obligations, with no circular assumptions

The geometric theorem requested by the user is **NOT yet proved
in Lean**. Existing actual/conditional modules divide the work:

1. **Algebraic original insertion — already constructed:**
   `DRR/Divisor/CurveInsertionMaps.arithmeticInsertion`,
   `CurveInsertionKernelCoherence`, with full H¹/torsion.
2. **Green insertion numerical primitive — constructed in
   isolated conditional modules:** `RepeatedPointGreenMetric`,
   `M5RepeatedPointMetricBridge`,
   `M5ActualChartDiagonalGreen`,
   `DeterminantFrameReverse`.
   These are NOT Hermitian metrics on the original DRR lines.
3. **Theta curvature cancellation — NEW field-valued algebraic
   proof source:** `Theorem1ThetaCurvatureAlgebra`.
   This is NOT a global Chern-form theorem and still requires
   a focused Lean check.
4. **Actual two-step determinant map coherence** for geometric
   P,Q insertions: attach existing generic
   `DRR/InsertionMaps/FiltrationTwoTerm` to the corresponding
   sheaf inclusions. CURRENTLY MISSING as a source-level geometric
   theorem; do not pass the desired isometry as a hypothesis.
5. **Actual analytic quotient norm and GAGA:** identify the
   complexification of `arithmeticInsertion` with the true
   analytic determinant sequence, and attach the locally
   constructed Green/residue metric to the quotient line.
   The required perfect Serre pairings and naturality in
   `Archimedean/GagaSerreDualityBridge` are not yet produced.
6. **Theta descent:** construct the original Pic^{g-1},
   theta line, Abel–Jacobi φ and pullback line isomorphism;
   prove the original ddbar Green form and the theta Chern
   form equality; the algebraic cancellation in (3) then
   completes the curvature calculation.

Only after (4)-(6) are kernel-checked can the `arithmeticInsertion`
map be asserted isometric with the *original* canonical metric.
No global source file in the present branch currently proves this.
Do not mistake a norm TRANSPORTED ALONG ONE GIVEN ISOMORPHISM for a
canonical metric on all determinant lines: that would assume away
path and presentation independence.

## 5. Verification

No Lean/Lake toolchain is present in this execution container,
and no current-branch GitHub Actions run has accepted these files.
`RequestProject/Verification/FaltingsTheorem1ThetaCurvatureAudit.lean`
imports the new curvature algebra source and prints its axioms.
The source has no declared `sorry` or `axiom`, but
**it is not typechecked**. Run exactly that audit in the
pinned local toolchain before accepting the algebraic milestone.


## 6. Further original-geometric Green producer (same iteration)

After the first mathematical audit, two more SOURCE modules were
pushed on `codex/faltings-branch`:

* `Theorem1OriginalGreenFrameInsertion.lean`
  (`fcb2d01`; topology/scope repairs `9a1b5df` and explicit area
  firewall `f1a56c4`): specializes the repeated-point potential
  and chosen-frame norm to
  `complexFibreMultiplicativeGreen` on the ORIGINAL
  complex fibre. Green symmetry comes from the actual theorem
  `complexFibreMultiplicativeGreen_reciprocity`, not from a
  hypothetical M5 spectral Green structure; diagonal
  `rho(q)= -Re(regularPart_q(q))` is computed from the constructed
  Green logarithmic regular part, and the exact leading
  ratio limit is REUSED from
  `complexFibreMultiplicativeGreen_ratio_limit`.
  This removes two old arbitrary scalar premises for the
  local chosen-frame construction.
* `Theorem1OriginalGreenResidueCovariance.lean`
  (`efc66de`): applies the existing ACTUAL analytic chart
  derivative theorem to the preceding Green ratio limit.
  For overlapping charts `w=f(z)` with f'(0)≠0, it derives
  the actual new-coordinate leading coefficient

       exp(rho_z - log |f'(0)|),

  with no separately supplied target-chart limit. This is the
  cotangent/tangent frame transformation the source requires
  for O(P)|P. Again: its global quotient-line metric and its
  equality with the geometric determinant quotient norm are
  NOT yet proved. The area P,A is still an arbitrary
  original positive smooth area; the canonical genus-g
  differential measure must still be identified.

`RequestProject/Verification/FaltingsTheorem1OriginalGreenInsertionAudit.lean`
was added (`cf1fde4`) and updated (`c2cef6a`) to check
the precise derived local statements. It has not been executed
with Lean. The section remains an auditable local proof source,
not a full Theorem 1(iii) kernel certificate.
