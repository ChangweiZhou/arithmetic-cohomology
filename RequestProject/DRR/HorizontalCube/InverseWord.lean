module

public import RequestProject.DRR.HorizontalCube.CofinalTwist

/-!
# Horizontal signed words are closed under inversion: explicit geometric maps

The signed horizontal word formalism already allows O(D) and O(-D) for
each finite-flat effective Cartier divisor D. This module constructs their
actual cancellation isomorphism from `downFactorIso`, `downUpIso` and
the original common-frame commutativity/associativity isomorphisms.

It then cancels whole words and uses uniqueness of a genuine sheaf inverse
to represent the inverse of ANY horizontally presented curve line, not
merely its Picard class. No global moving theorem is assumed.

Consequence for the DRR gap: a cofinal pair H and L tensor H of horizontal
presentations DOES imply a signed horizontal presentation of L. Cofinal
twisting is a useful geometric sufficient-condition formulation, but is
not already a proof of arbitrary-L CUBE.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalCube

variable {K : Type} [Field K] [NumberField K]

/-- Flip the sign on the SAME original finite-flat Cartier divisor. -/
def flipHorizontalStep (C : ProjectiveFlatRelativeCurve K) (s : HorizontalStep C) :
    HorizontalStep C where
  divisor := s.divisor
  positive := !s.positive

/-- A signed inverse word using only original horizontal divisor steps. -/
def flipHorizontalWord (C : ProjectiveFlatRelativeCurve K) :
    List (HorizontalStep C) → List (HorizontalStep C)
  | [] => []
  | s :: w => flipHorizontalStep C s :: flipHorizontalWord C w

/-- The actual tensor interchange of two middle locally rank-one factors.
This is a sheaf isomorphism, not a Picard equality. -/
def middleFactorsSwapIso (C : ProjectiveFlatRelativeCurve K)
    (A B D E : CurveLine C) :
    ((A.tensor C B).tensor C (D.tensor C E)).sheaf ≅
      ((A.tensor C D).tensor C (B.tensor C E)).sheaf :=
  tensorAssocLineIso _ _ _ A.rankOne B.rankOne (D.tensor C E).rankOne ≪≫
    sheafTensorIso (Iso.refl A.sheaf)
      ((tensorAssocLineIso _ _ _ B.rankOne D.rankOne E.rankOne).symm ≪≫
        sheafTensorIso (tensorCommLineIso _ _ B.rankOne D.rankOne)
          (Iso.refl E.sheaf) ≪≫
        tensorAssocLineIso _ _ _ D.rankOne B.rankOne E.rankOne) ≪≫
    (tensorAssocLineIso _ _ _ A.rankOne D.rankOne
      (B.tensor C E).rankOne).symm

/-- Actual cancellation of O(+D) with O(-D) in either sign order. -/
def horizontalStepCancellation (C : ProjectiveFlatRelativeCurve K)
    (s : HorizontalStep C) :
    ((s.line C).tensor C ((flipHorizontalStep C s).line C)).sheaf ≅
      (unitLine C).sheaf := by
  cases h : s.positive with
  | false =>
      simpa only [HorizontalStep.line, flipHorizontalStep, h, Bool.not_false,
        Bool.false_eq_true, if_false, if_true] using
        ((downFactorIso C s.divisor ((unitLine C).up C s.divisor)) ≪≫
          downUpIso C s.divisor (unitLine C))
  | true =>
      simpa only [HorizontalStep.line, flipHorizontalStep, h, Bool.not_true,
        if_false, if_true] using
        ((tensorCommLineIso _ _
            ((unitLine C).up C s.divisor).rankOne
            ((unitLine C).down C s.divisor).rankOne) ≪≫
          downFactorIso C s.divisor ((unitLine C).up C s.divisor) ≪≫
          downUpIso C s.divisor (unitLine C))

/-- Explicit tensor cancellation of a signed horizontal word with its
pointwise sign-flipped word. No determinant or CUBE theorem is assumed. -/
def horizontalWordCancellation (C : ProjectiveFlatRelativeCurve K)
    (w : List (HorizontalStep C)) :
    ((wordLine C w).tensor C (wordLine C (flipHorizontalWord C w))).sheaf ≅
      (unitLine C).sheaf := by
  induction w with
  | nil =>
      exact tensorUnitIso C (unitLine C)
  | cons s w ih =>
      exact middleFactorsSwapIso C
          (s.line C) (wordLine C w)
          ((flipHorizontalStep C s).line C)
          (wordLine C (flipHorizontalWord C w)) ≪≫
        sheafTensorIso (horizontalStepCancellation C s) ih ≪≫
        sheafTensorLeftUnitIso (unitLine C).sheaf

/-- Transport a horizontal presentation to the true inverse line using
the actual inverse-evaluation map, not an equality of Picard classes. -/
def horizontalPresentationInverse (C : ProjectiveFlatRelativeCurve K)
    (L : CurveLine C) (hL : HorizontalPresentation C L) :
    HorizontalPresentation C (L.inverse C) where
  word := flipHorizontalWord C hL.word
  iso :=
    inverseLineIso L.sheaf
      (wordLine C (flipHorizontalWord C hL.word)).sheaf
      (L.inverse C).sheaf
      L.rankOne
      (wordLine C (flipHorizontalWord C hL.word)).rankOne
      (L.inverse C).rankOne
      (sheafTensorIso hL.iso.symm (Iso.refl _) ≪≫
        horizontalWordCancellation C hL.word)
      (tensorInverseIso C L)

/-- The old geometric horizontal CUBE theorem applies to an actual inverse
presentation, without a new CUBE assumption for inverse line bundles. -/
theorem cube_inverse_of_horizontalPresentation (C : ProjectiveFlatRelativeCurve K)
    (L : CurveLine C) (hL : HorizontalPresentation C L)
    (M N : CurveLine C) :
    (L.inverse C).cross C (M.tensor C N) =
      (L.inverse C).cross C M * (L.inverse C).cross C N :=
  cube_of_horizontalPresentation C (L.inverse C)
    (horizontalPresentationInverse C L hL) M N

/-- Exact geometric converse to the cofinal-twist condition:
if H and L tensor H are actually horizontally presented, then L itself
has a signed horizontal presentation. The inverse is constructed above,
and cancellation uses the genuine line-sheaf associator and evaluation.
No statement about every invertible sheaf having such a presentation follows. -/
def horizontalPresentationOfCofinal (C : ProjectiveFlatRelativeCurve K)
    (L H : CurveLine C)
    (hH : HorizontalPresentation C H)
    (hLH : HorizontalPresentation C (L.tensor C H)) :
    HorizontalPresentation C L :=
  horizontalPresentationTransport C
    (horizontalPresentationTensor C hLH
      (horizontalPresentationInverse C H hH))
    (tensorAssocLineIso _ _ _
      L.rankOne H.rankOne (H.inverse C).rankOne ≪≫
      sheafTensorIso (Iso.refl L.sheaf) (tensorInverseIso C H) ≪≫
      sheafTensorRightUnitIso L.sheaf)

end ArithCoh.DRR.HorizontalCube
