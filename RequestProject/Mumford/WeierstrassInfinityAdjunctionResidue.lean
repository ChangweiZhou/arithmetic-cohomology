module

public import RequestProject.Mumford.WeierstrassInfinityDualizingSheaf
public import RequestProject.Mumford.PlaneAdjunctionBaseChange

/-!
# The ORIGINAL infinity dualizing generator restricts to dx/G_z

We already constructed a genuine, everywhere invertible adjunction
line on the ORIGINAL Weierstrass infinity chart B=R[x,z]/(G),
including singular fibres, without substituting Kahler differentials
for the dualizing sheaf.

The earlier PlaneChartAdjunction code gives an actual B_q-linear
equivalence from the localized original adjunction line to the
TRUE Kähler differential module on D(q), where q=G_z is invertible.
Its conormal and determinant components were independently derived
from the original equation; no comparison map is provided as an
argument.

Here we specialize that construction to the actual Y-chart,
and prove that it sends the normalized original adjunction generator
to the already constructed regular differential dx/G_z, with
coefficient exactly ONE. This anchors the integral adjunction
normalization even at fibres where Omega[B/R] fails to be a line.
The projective proper-curve and Hodge determinant comparison remain open.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
open scoped TensorProduct
open KaehlerDifferential
open ArithCoh.Mumford.PlaneSmoothResidue
open ArithCoh.Mumford.PlaneResidueNaturality

namespace ArithCoh.Mumford.WeierstrassChart

variable {R : Type*} [CommRing R] (a : WeierstrassChart R)
private abbrev F := infinityEquation a
private abbrev B := infinityAffineRing a
private abbrev Bq := infinityDerivativeOpen a

/-- A concrete decomposable representative of the distinguished
ORIGINAL adjunction generator, using its actual exterior and
conormal-dual frames. -/
noncomputable def infinityAdjunctionPureGenerator : infinityAdjunctionLine a :=
  ((ArithCoh.RelativeCanonical.determinantFrame
      (formsBasis R (F a))).symm 1) ⊗ₜ[B a]
    ((PrincipalConormalFrame.normalFrame (F a)
      (infinityEquation_regular a)).symm 1)

/-- The pure tensor evaluates to exactly one in the canonical
adjunction coordinates. -/
theorem infinityAdjunctionPureGenerator_coordinate :
    infinityAdjunctionCoordinate a (infinityAdjunctionPureGenerator a) = 1 := by
  unfold infinityAdjunctionCoordinate infinityAdjunctionPureGenerator
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul]
  simp

/-- This pure tensor is literally the PREVIOUS canonical generator,
not a new arbitrary local normalization. -/
theorem infinityAdjunctionPureGenerator_eq :
    infinityAdjunctionPureGenerator a = infinityAdjunctionGenerator a := by
  apply (infinityAdjunctionCoordinate a).injective
  rw [infinityAdjunctionPureGenerator_coordinate,
    infinityAdjunctionGenerator_coordinate]

/-- Original adjunction line localized to the smooth derivative open,
mapped to the ACTUAL Kähler differential module by the geometric
conormal/exterior-base-change construction. -/
noncomputable def infinityAdjunctionToKaehler :
    Bq a ⊗[B a] infinityAdjunctionLine a ≃ₗ[Bq a] Ω[Bq a⁄R] :=
  (PlaneAdjunctionBaseChange.adjunctionInputBaseChange
    R (F a) (infinityEquation_regular a)).trans
    (PlaneChartAdjunction.adjunctionEquiv
      R (F a) (infinityEquation_regular a))

/-- Compare normalized residues of the TWO independently constructed
geometric maps on a pure tensor; the coefficient is the image of
the ORIGINAL integral adjunction coordinate. -/
theorem infinityAdjunctionToKaehler_pure_coordinate
    (t : AmbientDeterminant R (F a))
    (φ : Module.Dual (B a) (EquationIdeal R (F a)).Cotangent) :
    chartResidueEquiv R (F a)
      (infinityAdjunctionToKaehler a (1 ⊗ₜ[B a] (t ⊗ₜ[B a] φ))) =
      algebraMap (B a) (Bq a)
        (infinityAdjunctionCoordinate a (t ⊗ₜ[B a] φ)) := by
  unfold infinityAdjunctionToKaehler
  rw [LinearEquiv.trans_apply,
    PlaneAdjunctionBaseChange.adjunctionInputBaseChange_tmul,
    PlaneAdjunctionBaseChange.chartResidue_adjunction_tmul,
    PlaneAdjunctionBaseChange.determinantBaseChange_coordinate,
    PlaneAdjunctionBaseChange.normalBaseChange_equation]
  change
    (algebraMap (B a) (Bq a)
      (ArithCoh.RelativeCanonical.determinantFrame (formsBasis R (F a)) t) * 1) *
      (algebraMap (B a) (Bq a) (φ (equationClass R (F a))) * 1) =
      algebraMap (B a) (Bq a)
        (ArithCoh.RelativeCanonical.determinantFrame
          (formsBasis R (F a)) t * φ (equationClass R (F a)))
  simp only [mul_one, map_mul]

/-- A geometric compatibility square, with NO hypothesis identifying
unrelated line objects:

  original adjunction generator |_D(G_z) = dx/G_z

inside the original chart's actual Kähler differential module. -/
theorem infinityAdjunctionGenerator_maps_to_dx_over_Gz :
    infinityAdjunctionToKaehler a
        (1 ⊗ₜ[B a] infinityAdjunctionGenerator a) =
      infinityDifferentialFrame a 1 := by
  rw [← infinityAdjunctionPureGenerator_eq]
  apply (chartResidueEquiv R (F a)).injective
  rw [infinityAdjunctionPureGenerator, infinityAdjunctionToKaehler_pure_coordinate]
  rw [← infinityAdjunctionPureGenerator,
    infinityAdjunctionPureGenerator_coordinate, map_one]
  exact (infinityDifferentialFrame_residue a).symm

end ArithCoh.Mumford.WeierstrassChart
