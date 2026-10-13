module

public import RequestProject.Mumford.OriginalS6HeightOneAtlasChangeGroupoid
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasRefinementComparison
public import RequestProject.Mumford.OriginalS6HeightOnePositiveNormNaturality

/-!
# G1.9 — the TRUE original height-one atlas-change maps factor through
# a two-atlas common refinement, for BOTH omega and omega²

The original curve already has a literal affine intersection cover
  W_(i,j) = a.U_i ∩ b.U_j
for two independently chosen finite affine omega atlases. Its two
actual restricted frame systems form the mixed common atlas m
and the reversed presentation m' = swapOriginalOmegaFrames(m).

Previously:
  * the true original SHEAF change a->b was factored through
    a->m->m'->b for omega and omega² separately;
  * the same-cover geometric m'<->m multiplication square was
    carried through the genuine height-one B_v-algebra;
  * the native exterior-norm comparison and its positive
    quotient/dual mate commute for that middle square;
  * the actual arbitrary atlas B_v-section changes were constructed
    by scalar extension of the original genuine sheaf-section maps,
    including their triple-chart cocycle.

This file gives the now exact height-one analogue of the sheaf
three-arrow factorization: the actual B_v-linear original omega
and omega² atlas changes from arbitrary a to arbitrary b are
the composites of those three ORIGINAL localized section arrows.

The factorization comes exclusively from the proved genuine
B_v-section groupoid. It does NOT silently identify its middle
arrow m->m' with the inverse of the old framed gauge arrow
m'->m; proving that IDENTIFICATION is part of G1.9.

In particular, the only remaining original-cover multiplicative
naturality work is to identify the middle arrows and prove that
the outer maps a->m and m'->b commute with the actual geometric
P tensor_B P -> T multiplication; their norm/dual naturality
then follows by composing the previous positive norm squares.

These are uncompiled source candidates, NOT global Mumford/DRR
results. No Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

local instance originalCurveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

private noncomputable abbrev intersectionFrames :=
  twoAtlasMixedFrames C a b

private noncomputable abbrev oppositeIntersectionFrames :=
  swapOriginalOmegaFrames C (intersectionFrames C a b)

/-- The EXACT original height-one omega atlas section change
a->b factors through the actual intersection presentation:
  a -> mixed(a,b) -> swap(mixed(a,b)) -> b.
Every arrow is a genuine B_v-linear base change of the original
geometric chart-sheaf section equivalence. -/
theorem originalOmegaHeightOneAtlasChange_threeArrow :
    ((originalOmegaHeightOneAtlasChange C E a
        (intersectionFrames C a b) v).trans
      (originalOmegaHeightOneAtlasChange C E
        (intersectionFrames C a b)
        (oppositeIntersectionFrames C a b) v)).trans
      (originalOmegaHeightOneAtlasChange C E
        (oppositeIntersectionFrames C a b) b v) =
    originalOmegaHeightOneAtlasChange C E a b v := by
  rw [originalOmegaHeightOneAtlasChange_trans C E a
      (intersectionFrames C a b) v
      (oppositeIntersectionFrames C a b)]
  exact originalOmegaHeightOneAtlasChange_trans C E a
    (oppositeIntersectionFrames C a b) v b

/-- SAME three-arrow factorization on the independently
constructed ORIGINAL omega²|E section modules, with the
same actual intersection atlas and localized B_v. -/
theorem originalOmegaSquaredHeightOneAtlasChange_threeArrow :
    ((originalOmegaSquaredHeightOneAtlasChange C E a
        (intersectionFrames C a b) v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E
        (intersectionFrames C a b)
        (oppositeIntersectionFrames C a b) v)).trans
      (originalOmegaSquaredHeightOneAtlasChange C E
        (oppositeIntersectionFrames C a b) b v) =
    originalOmegaSquaredHeightOneAtlasChange C E a b v := by
  rw [originalOmegaSquaredHeightOneAtlasChange_trans C E a
      (intersectionFrames C a b) v
      (oppositeIntersectionFrames C a b)]
  exact originalOmegaSquaredHeightOneAtlasChange_trans C E a
    (oppositeIntersectionFrames C a b) v b

end ArithCoh.Mumford.OriginalS6Divisor
