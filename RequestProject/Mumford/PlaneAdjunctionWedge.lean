module

public import RequestProject.Mumford.PlaneChartAdjunction
public import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-!
# Intrinsic normalization of the actual plane adjunction

The localized residue adjunction sends `(e wedge dF) tensor phi` to
`phi([F])` times the image of `e` in the actual differential quotient.
These actual wedges span the ambient determinant, so this condition
uniquely determines the map. It expresses its normalization using actual
exterior products and the actual conormal/differential sequence.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneAdjunctionWedge

open PlaneSmoothResidue PlaneChartAdjunction

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : Module (PlaneRing R F) (DerivativeChart R F) := Algebra.toModule
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule

def conormalWedge (e : ChartForms R F) : ChartAmbientDeterminant R F :=
  exteriorPower.ιMulti (DerivativeChart R F) 2 ![e, chartDf R F]

theorem determinant_conormalWedge (e : ChartForms R F) :
    RelativeCanonical.determinantFrame (chartFormsBasis R F) (conormalWedge R F e) =
      chartGradientMap R F e := by
  rw [conormalWedge, RelativeCanonical.determinantFrame_ιMulti, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    chartFormsBasis_repr_df, chartGradientMap_apply]
  ring

/-- Actual wedges with `dF` span the actual ambient determinant on this principal chart. -/
theorem conormalWedge_surjective : Function.Surjective (conormalWedge R F) := by
  intro t
  obtain ⟨η, hη⟩ := chartResidueMap_surjective R F
    (RelativeCanonical.determinantFrame (chartFormsBasis R F) t)
  obtain ⟨e, he⟩ := chartFormsMap_surjective R F η
  refine ⟨e, (RelativeCanonical.determinantFrame (chartFormsBasis R F)).injective ?_⟩
  rw [determinant_conormalWedge, ← chartResidueMap_formsMap, he, hη]

variable (hF : F ∈ nonZeroDivisors (Ambient R))

/-- The normalization uses the actual wedge and actual quotient map. -/
theorem adjunctionEquiv_conormalWedge (e : ChartForms R F)
    (φ : Module.Dual (DerivativeChart R F) (ChartConormal R F)) :
    adjunctionEquiv R F hF (conormalWedge R F e ⊗ₜ φ) =
      φ (chartEquationClass R F) • chartFormsMap R F e := by
  rw [adjunctionEquiv_tmul, determinant_conormalWedge]
  apply (chartResidueEquiv R F).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]
  have h : chartResidueEquiv R F (chartFormsMap R F e) = chartGradientMap R F e :=
    chartResidueMap_formsMap R F e
  rw [h, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- This intrinsic normalization determines the actual local adjunction uniquely. -/
theorem adjunction_unique
    (g : ChartAmbientDeterminant R F ⊗[DerivativeChart R F]
      Module.Dual (DerivativeChart R F) (ChartConormal R F) →ₗ[DerivativeChart R F]
        Ω[DerivativeChart R F⁄R])
    (hg : ∀ e φ, g (conormalWedge R F e ⊗ₜ φ) =
      φ (chartEquationClass R F) • chartFormsMap R F e) :
    g = (adjunctionEquiv R F hF).toLinearMap := by
  apply TensorProduct.ext'
  intro t φ
  obtain ⟨e, rfl⟩ := conormalWedge_surjective R F t
  exact (hg e φ).trans (adjunctionEquiv_conormalWedge R F hF e φ).symm

end ArithCoh.Mumford.PlaneAdjunctionWedge
