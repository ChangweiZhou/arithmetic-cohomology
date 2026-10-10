module

public import RequestProject.Mumford.PlaneAdjunctionIsomorphism

/-!
# Actual affine plane residue for a unimodular gradient

The two partial derivatives jointly generating the unit ideal suffice for
the actual residue map to be an isomorphism. No single derivative need be a
unit. Together with the proved regular principal conormal frame, this gives
the actual adjunction equivalence on the entire affine plane curve.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneUnimodularResidue

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction

def BezoutGradient : Prop := ∃ u v : PlaneRing R F,
  u * partialCoordinate R F 0 + v * partialCoordinate R F 1 = 1

theorem bezoutGradient_of_span_top
    (h : Ideal.span {partialCoordinate R F 0, partialCoordinate R F 1} = ⊤) :
    BezoutGradient R F := by
  apply Ideal.mem_span_pair.mp
  rw [h]
  trivial

theorem gradientMap_ker (h : BezoutGradient R F) :
    LinearMap.ker (gradientMap R F) = LinearMap.ker (formsMap R F) := by
  obtain ⟨u, v, huv⟩ := h
  apply le_antisymm
  · intro e he
    have he' : (PlaneSmoothResidue.formsBasis R F).repr e 0 * partialCoordinate R F 1 =
        (PlaneSmoothResidue.formsBasis R F).repr e 1 * partialCoordinate R F 0 :=
      sub_eq_zero.mp he
    rw [formsMap_ker, Submodule.mem_span_singleton]
    refine ⟨u * (PlaneSmoothResidue.formsBasis R F).repr e 0 +
      v * (PlaneSmoothResidue.formsBasis R F).repr e 1, ?_⟩
    apply (PlaneSmoothResidue.formsBasis R F).repr.injective
    ext i
    fin_cases i
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, formsBasis_repr_df]
      change (u * (PlaneSmoothResidue.formsBasis R F).repr e 0 +
        v * (PlaneSmoothResidue.formsBasis R F).repr e 1) * partialCoordinate R F 0 =
          (PlaneSmoothResidue.formsBasis R F).repr e 0
      linear_combination (PlaneSmoothResidue.formsBasis R F).repr e 0 * huv - v * he'
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, formsBasis_repr_df]
      change (u * (PlaneSmoothResidue.formsBasis R F).repr e 0 +
        v * (PlaneSmoothResidue.formsBasis R F).repr e 1) * partialCoordinate R F 1 =
          (PlaneSmoothResidue.formsBasis R F).repr e 1
      linear_combination (PlaneSmoothResidue.formsBasis R F).repr e 1 * huv + u * he'
  · exact ker_formsMap_le_gradientMap R F

theorem residueMap_injective (h : BezoutGradient R F) : Function.Injective (residueMap R F) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  obtain ⟨e, rfl⟩ := formsMap_surjective R F η
  rw [residueMap_formsMap] at hη
  have he : e ∈ LinearMap.ker (formsMap R F) := by
    rw [← gradientMap_ker R F h]
    exact hη
  exact he

theorem residueMap_surjective (h : BezoutGradient R F) : Function.Surjective (residueMap R F) := by
  obtain ⟨u, v, huv⟩ := h
  intro a
  refine ⟨(a * v) • KaehlerDifferential.D R (PlaneRing R F) (coordinate R F 0) +
    (-a * u) • KaehlerDifferential.D R (PlaneRing R F) (coordinate R F 1), ?_⟩
  rw [map_add, map_smul, map_smul, residueMap_du, residueMap_dv, smul_eq_mul, smul_eq_mul]
  linear_combination a * huv

/-- The actual residue equivalence on the entire affine plane quotient. -/
def residueEquiv (h : BezoutGradient R F) :
    Ω[PlaneRing R F⁄R] ≃ₗ[PlaneRing R F] PlaneRing R F :=
  LinearEquiv.ofBijective (residueMap R F)
    ⟨residueMap_injective R F h, residueMap_surjective R F h⟩

/-- Actual affine adjunction without choosing a derivative-unit chart. -/
def adjunctionEquiv (hF : F ∈ nonZeroDivisors (Ambient R)) (h : BezoutGradient R F) :
    AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent ≃ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R] :=
  (TensorProduct.congr
    (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F))
    (PrincipalConormalFrame.normalFrame F hF)).trans
    ((TensorProduct.lid _ _).trans (residueEquiv R F h).symm)

end ArithCoh.Mumford.PlaneUnimodularResidue
