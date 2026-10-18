module

public import RequestProject.DRR.HorizontalCube.InverseWord

/-!
# Original two-divisor geometry: CUBE and RR for L ≅ O(E-F)

The existing signed-word API proves CUBE for a line *given* a horizontal
presentation. Here we construct that presentation from just TWO actual
finite-flat effective relative Cartier divisors E and F. The source sheaf
is the genuine O(E) ⊗ O(-F), not an arbitrary abstract class in Pic(O_K).

The cross-effect against any original background line N is evaluated
explicitly as Norm_E(N) * Norm_F(N)^-1 using the original finite-flat norms.
For an original L, only an ACTUAL sheaf isomorphism from that two-divisor
line to L is accepted; no CUBE/DRR identity is put into the input.

The missing geometry for arbitrary L is therefore: PRODUCE such E,F and the
sheaf isomorphism, with suitable finite-flat Cartier properties. It is not
proved by this file. Vertical components and the primitive relative section
moving argument remain open.

All theorems in this module are Picard-class statements. This source has not
been typechecked in this iteration.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalCube

variable {K : Type} [Field K] [NumberField K]

/-- The *actual* positive finite-flat Cartier divisor line is a one-step
horizontal word; the only equivalence is the original tensor right unitor. -/
def positiveDivisorPresentation (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    HorizontalPresentation C ((unitLine C).up C E) where
  word := [⟨E, true⟩]
  iso := by
    change (((unitLine C).up C E).tensor C (unitLine C)).sheaf ≅
      ((unitLine C).up C E).sheaf
    exact tensorUnitIso C ((unitLine C).up C E)

/-- The actual negative divisor ideal line is also a one-step word. -/
def negativeDivisorPresentation (C : ProjectiveFlatRelativeCurve K)
    (F : RelEffCartierDivisor C.f) :
    HorizontalPresentation C ((unitLine C).down C F) where
  word := [⟨F, false⟩]
  iso := by
    change (((unitLine C).down C F).tensor C (unitLine C)).sheaf ≅
      ((unitLine C).down C F).sheaf
    exact tensorUnitIso C ((unitLine C).down C F)

/-- An original geometric difference of two finite-flat relative Cartier
divisor lines. No abstract or freely chosen Picard class occurs. -/
def twoDivisorLine (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) : CurveLine C :=
  ((unitLine C).up C E).tensor C ((unitLine C).down C F)

/-- Actual two-step horizontal presentation O(E-F) from the original
positive/negative Cartier sheaf constructions and their tensor associator. -/
def twoDivisorPresentation (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    HorizontalPresentation C (twoDivisorLine C E F) :=
  horizontalPresentationTensor C
    (positiveDivisorPresentation C E) (negativeDivisorPresentation C F)

/-- The exact geometric cross-effect of O(E-F) against an arbitrary
original locally rank-one N, expressed using the actual finite-flat norms.
It follows from signed insertion and does not assume generalized CUBE. -/
theorem twoDivisor_cross (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : CurveLine C) :
    (twoDivisorLine C E F).cross C N =
      N.norm C E * (N.norm C F)⁻¹ := by
  calc
    (twoDivisorLine C E F).cross C N =
        (wordLine C (twoDivisorPresentation C E F).word).cross C N :=
      cross_congr C (twoDivisorPresentation C E F).iso.symm
        (Iso.refl N.sheaf)
    _ = wordCost C N (twoDivisorPresentation C E F).word :=
      word_cross C (twoDivisorPresentation C E F).word N
    _ = N.norm C E * (N.norm C F)⁻¹ := by
      simp [twoDivisorPresentation, horizontalPresentationTensor,
        positiveDivisorPresentation, negativeDivisorPresentation,
        wordCost, HorizontalStep.cost]

/-- An actual sheaf isomorphism O(E-F) ≅ L is sufficient to BUILD the
signed horizontal presentation of L. No presentation is postulated. -/
def presentationOfTwoDivisors (C : ProjectiveFlatRelativeCurve K)
    (L : CurveLine C) (E F : RelEffCartierDivisor C.f)
    (e : (twoDivisorLine C E F).sheaf ≅ L.sheaf) :
    HorizontalPresentation C L :=
  horizontalPresentationTransport C (twoDivisorPresentation C E F) e

/-- Explicit original finite-flat norm calculation for a genuinely
two-divisor-represented L. -/
theorem cross_of_twoDivisorIsomorphism (C : ProjectiveFlatRelativeCurve K)
    (L N : CurveLine C) (E F : RelEffCartierDivisor C.f)
    (e : (twoDivisorLine C E F).sheaf ≅ L.sheaf) :
    L.cross C N = N.norm C E * (N.norm C F)⁻¹ := by
  calc
    L.cross C N = (twoDivisorLine C E F).cross C N :=
      cross_congr C e.symm (Iso.refl N.sheaf)
    _ = N.norm C E * (N.norm C F)⁻¹ :=
      twoDivisor_cross C E F N

/-- Full class-level CUBE for the genuine L ≅ O(E-F), proved from
the two original finite-flat Cartier divisors. -/
theorem cube_of_twoDivisorIsomorphism (C : ProjectiveFlatRelativeCurve K)
    (L M N : CurveLine C) (E F : RelEffCartierDivisor C.f)
    (e : (twoDivisorLine C E F).sheaf ≅ L.sheaf) :
    L.cross C (M.tensor C N) = L.cross C M * L.cross C N :=
  cube_of_horizontalPresentation C L
    (presentationOfTwoDivisors C L E F e) M N

/-- Relative Picard-class RR for an original L known geometrically as
O(E-F); neither the RR conclusion nor either CUBE instance is assumed. -/
theorem relativeRR_of_twoDivisorIsomorphism
    (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (E F : RelEffCartierDivisor C.f)
    (e : (twoDivisorLine C.toProjectiveFlatRelativeCurve E F).sheaf ≅ L.sheaf) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda
        C.toProjectiveFlatRelativeCurve ^ 2 *
      L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ :=
  relativeRR_of_horizontalPresentation C L
    (presentationOfTwoDivisors C.toProjectiveFlatRelativeCurve L E F e)

/-- Absolute Picard-class DRR for a genuine two-Cartier presentation,
consuming only the EXTERNAL structure-sheaf Mumford normalization. -/
theorem absoluteRR_of_twoDivisorIsomorphism_of_mumford
    (C : LCIProjectiveFlatRelativeCurve K)
    (L : CurveLine C.toProjectiveFlatRelativeCurve)
    (E F : RelEffCartierDivisor C.f)
    (e : (twoDivisorLine C.toProjectiveFlatRelativeCurve E F).sheaf ≅ L.sheaf)
    (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 12 =
      kappa * delta *
      (L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹) ^ 6 :=
  absoluteRR_of_horizontalPresentation_of_mumford C L
    (presentationOfTwoDivisors C.toProjectiveFlatRelativeCurve L E F e)
    kappa delta hmum

end ArithCoh.DRR.HorizontalCube
