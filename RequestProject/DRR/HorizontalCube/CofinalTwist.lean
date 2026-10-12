module

public import RequestProject.DRR.HorizontalCube.RelativeRR

/-!
# Cofinal horizontal twists: a genuine descent of CUBE to an arbitrary line

A line L need not have a horizontal signed-divisor presentation itself.
If H and L tensor H BOTH have actual horizontal presentations, then
the *existing geometric* insertion/norm CUBE supplies a cubicity equation for
L by cancellation. This constructs the two required CUBE inputs to
`relativeRR_of_two_cube_instances`, and also gives full cubicity for L.

Only the existence of a suitable H for every original L remains open.
No arbitrary-L moving lemma, CUBE conclusion, determinant equality,
Mumford comparison or metric is packed into a data structure.

All conclusions of the present file are Picard-class statements, not
canonical integral line-level isomorphisms.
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

/-- Cross-effect linearity in the first slot under tensoring by an actual
horizontal word. This is derived by induction from the genuine signed
divisor insertion and the sheaf tensor associator, not from general CUBE. -/
theorem cross_word_tensor_left (C : ProjectiveFlatRelativeCurve K)
    (w : List (HorizontalStep C)) (L N : CurveLine C) :
    ((wordLine C w).tensor C L).cross C N =
      (wordLine C w).cross C N * L.cross C N := by
  induction w with
  | nil =>
      change ((unitLine C).tensor C L).cross C N =
        (unitLine C).cross C N * L.cross C N
      rw [cross_congr C (tensorUnitIso C L) (Iso.refl N.sheaf),
        cross_unit_left, one_mul]
  | cons s w ih =>
      calc
        ((wordLine C (s :: w)).tensor C L).cross C N =
            ((s.line C).tensor C ((wordLine C w).tensor C L)).cross C N := by
          exact cross_congr C
            (tensorAssocLineIso _ _ _
              (s.line C).rankOne (wordLine C w).rankOne L.rankOne)
            (Iso.refl N.sheaf)
        _ = ((wordLine C w).tensor C L).cross C N * s.cost C N :=
          s.cross_tensor_left C ((wordLine C w).tensor C L) N
        _ = (wordLine C (s :: w)).cross C N * L.cross C N := by
          rw [ih, wordLine, s.cross_tensor_left C (wordLine C w) N]
          ac_rfl

/-- The same first-slot linearity for an actual presented sheaf H,
including its chosen presentation isomorphism. -/
theorem cross_tensor_left_of_horizontalPresentation (C : ProjectiveFlatRelativeCurve K)
    (H L N : CurveLine C) (hH : HorizontalPresentation C H) :
    (H.tensor C L).cross C N = H.cross C N * L.cross C N := by
  calc
    _ = ((wordLine C hH.word).tensor C L).cross C N :=
      cross_congr C (sheafTensorIso hH.iso.symm (Iso.refl L.sheaf))
        (Iso.refl N.sheaf)
    _ = (wordLine C hH.word).cross C N * L.cross C N :=
      cross_word_tensor_left C hH.word L N
    _ = _ := by rw [cross_congr C hH.iso (Iso.refl N.sheaf)]

/-- First-slot linearity when the known horizontal factor is on the right.
The symmetry is supplied by the original actual tensor-commutativity iso. -/
theorem cross_tensor_right_of_horizontalPresentation (C : ProjectiveFlatRelativeCurve K)
    (L H N : CurveLine C) (hH : HorizontalPresentation C H) :
    (L.tensor C H).cross C N = L.cross C N * H.cross C N := by
  calc
    _ = (H.tensor C L).cross C N :=
      cross_congr C
        (tensorCommLineIso _ _ L.rankOne H.rankOne) (Iso.refl N.sheaf)
    _ = H.cross C N * L.cross C N :=
      cross_tensor_left_of_horizontalPresentation C H L N hH
    _ = _ := mul_comm _ _

/-- A cofinal horizontal twist is enough to prove *all* two-variable CUBE
equations for the original L. The two presentation hypotheses are geometric
and do not themselves assume CUBE or RR. -/
theorem cube_of_cofinal_horizontalPresentation (C : ProjectiveFlatRelativeCurve K)
    (L H : CurveLine C)
    (hH : HorizontalPresentation C H)
    (hLH : HorizontalPresentation C (L.tensor C H))
    (M N : CurveLine C) :
    L.cross C (M.tensor C N) = L.cross C M * L.cross C N := by
  have hc := cube_of_horizontalPresentation C (L.tensor C H) hLH M N
  have hh := cube_of_horizontalPresentation C H hH M N
  rw [cross_tensor_right_of_horizontalPresentation C L H (M.tensor C N) hH,
    cross_tensor_right_of_horizontalPresentation C L H M hH,
    cross_tensor_right_of_horizontalPresentation C L H N hH, hh] at hc
  have hc' :
      L.cross C (M.tensor C N) * (H.cross C M * H.cross C N) =
        (L.cross C M * L.cross C N) * (H.cross C M * H.cross C N) := by
    convert hc using 1 <;> ac_rfl
  exact mul_right_cancel hc'

/-- The structure line has a literal empty signed-horizontal-word
presentation; this is the zero-cost anchor used in regressions. -/
def horizontalPresentationUnit (C : ProjectiveFlatRelativeCurve K) :
    HorizontalPresentation C (unitLine C) where
  word := []
  iso := Iso.refl _

/-- A genuinely horizontally presented line automatically has a cofinal
anchor. This uses the *actual* tensor-closure proof of presentations. -/
def horizontalPresentationUnitAnchor (C : ProjectiveFlatRelativeCurve K)
    (L : CurveLine C) (hL : HorizontalPresentation C L) :
    HorizontalPresentation C (L.tensor C (unitLine C)) :=
  horizontalPresentationTensor C hL (horizontalPresentationUnit C)

/-- Actual relative Picard-class RR for the original L from a cofinal
horizontal twist pair, via the two concrete CUBE instances. -/
theorem relativeRR_of_cofinal_horizontalPresentation (C : LCIProjectiveFlatRelativeCurve K)
    (L H : CurveLine C.toProjectiveFlatRelativeCurve)
    (hH : HorizontalPresentation C.toProjectiveFlatRelativeCurve H)
    (hLH : HorizontalPresentation C.toProjectiveFlatRelativeCurve
      (L.tensor C.toProjectiveFlatRelativeCurve H)) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹ := by
  apply relativeRR_of_two_cube_instances C L
  · exact cube_of_cofinal_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L H hH hLH (omegaLine C) (L.inverse C.toProjectiveFlatRelativeCurve)
  · exact cube_of_cofinal_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L H hH hLH L (L.inverse C.toProjectiveFlatRelativeCurve)

/-- The absolute Picard-class DRR consequence after the external Mumford
structure-sheaf normalization. The real remaining geometric producer is a
cofinal horizontal twist pair for the given L. -/
theorem absoluteRR_of_cofinal_horizontalPresentation_of_mumford
    (C : LCIProjectiveFlatRelativeCurve K)
    (L H : CurveLine C.toProjectiveFlatRelativeCurve)
    (hH : HorizontalPresentation C.toProjectiveFlatRelativeCurve H)
    (hLH : HorizontalPresentation C.toProjectiveFlatRelativeCurve
      (L.tensor C.toProjectiveFlatRelativeCurve H))
    (kappa delta : CommRing.Pic (𝓞 K))
    (hmum : (unitLine C.toProjectiveFlatRelativeCurve).lambda
      C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta) :
    L.lambda C.toProjectiveFlatRelativeCurve ^ 12 = kappa * delta *
      (L.cross C.toProjectiveFlatRelativeCurve L *
        (L.cross C.toProjectiveFlatRelativeCurve (omegaLine C))⁻¹) ^ 6 := by
  apply absoluteRR_of_two_cube_instances_of_mumford C L
  · exact cube_of_cofinal_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L H hH hLH (omegaLine C) (L.inverse C.toProjectiveFlatRelativeCurve)
  · exact cube_of_cofinal_horizontalPresentation C.toProjectiveFlatRelativeCurve
      L H hH hLH L (L.inverse C.toProjectiveFlatRelativeCurve)
  · exact hmum

end ArithCoh.DRR.HorizontalCube
