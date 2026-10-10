module

public import RequestProject.Mumford.PlaneSmoothAdjunction
public import RequestProject.RelativeCanonical.ExteriorFrameTransition

/-!
# Intrinsic normalization of smooth affine plane adjunction

The actual smooth affine adjunction is uniquely characterized by the conormal
wedge identity. Replacing the defining equation by any polynomial unit multiple
preserves the resulting map, without selecting a unit partial derivative.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneSmoothNormalization

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) :=
  Monoid.toMulAction (PlaneRing R F)

def conormalWedge (e : Forms R F) : AmbientDeterminant R F :=
  exteriorPower.ιMulti (PlaneRing R F) 2 ![e, df R F]

theorem determinant_conormalWedge (e : Forms R F) :
    RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)
        (conormalWedge R F e) = gradientMap R F e := by
  rw [conormalWedge, RelativeCanonical.determinantFrame_ιMulti, Module.Basis.det_apply,
    Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    formsBasis_repr_df, gradientMap_apply]
  ring

variable (h : PlaneUnimodularResidue.BezoutGradient R F)

include h in
theorem conormalWedge_surjective : Function.Surjective (conormalWedge R F) := by
  intro t
  obtain ⟨η, hη⟩ := PlaneUnimodularResidue.residueMap_surjective R F h
    (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t)
  obtain ⟨e, he⟩ := formsMap_surjective R F η
  refine ⟨e, (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F)).injective ?_⟩
  rw [determinant_conormalWedge, ← residueMap_formsMap, he, hη]

variable (hF : F ∈ nonZeroDivisors (Ambient R))

theorem adjunctionEquiv_tmul (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    PlaneUnimodularResidue.adjunctionEquiv R F hF h (t ⊗ₜ φ) =
      (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
        φ (equationClass R F)) • (PlaneUnimodularResidue.residueEquiv R F h).symm 1 := by
  change (PlaneUnimodularResidue.residueEquiv R F h).symm
    (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
      PrincipalConormalFrame.normalFrame F hF φ) = _
  rw [PrincipalConormalFrame.normalFrame_apply]
  have hc : PrincipalConormalFrame.equationClass F = equationClass R F := rfl
  rw [hc]
  let a := RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
    φ (equationClass R F)
  change (PlaneUnimodularResidue.residueEquiv R F h).symm a =
    a • (PlaneUnimodularResidue.residueEquiv R F h).symm 1
  calc
    _ = (PlaneUnimodularResidue.residueEquiv R F h).symm (a • (1 : PlaneRing R F)) := by
      rw [smul_eq_mul, mul_one]
    _ = _ := (PlaneUnimodularResidue.residueEquiv R F h).symm.map_smul a 1

theorem adjunctionEquiv_conormalWedge (e : Forms R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    PlaneUnimodularResidue.adjunctionEquiv R F hF h (conormalWedge R F e ⊗ₜ φ) =
      φ (equationClass R F) • formsMap R F e := by
  rw [adjunctionEquiv_tmul, determinant_conormalWedge]
  apply (PlaneUnimodularResidue.residueEquiv R F h).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]
  have he : PlaneUnimodularResidue.residueEquiv R F h (formsMap R F e) =
    gradientMap R F e := residueMap_formsMap R F e
  rw [he, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- Intrinsic conormal normalization uniquely determines the actual affine map. -/
theorem adjunction_unique
    (g : AmbientDeterminant R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent →ₗ[PlaneRing R F]
        Ω[PlaneRing R F⁄R])
    (hg : ∀ e φ, g (conormalWedge R F e ⊗ₜ φ) =
      φ (equationClass R F) • formsMap R F e) :
    g = (PlaneUnimodularResidue.adjunctionEquiv R F hF h).toLinearMap := by
  apply TensorProduct.ext'
  intro t φ
  obtain ⟨e, rfl⟩ := conormalWedge_surjective R F h t
  exact (hg e φ).trans (adjunctionEquiv_conormalWedge R F h hF e φ).symm

variable (w : (Ambient R)ˣ)

/-- The actual rescaled residue remains invertible for a unimodular gradient. -/
def rescaledResidueEquiv : Ω[PlaneRing R F⁄R] ≃ₗ[PlaneRing R F] PlaneRing R F :=
  (PlaneUnimodularResidue.residueEquiv R F h).trans
    (LinearEquiv.smulOfUnit (quotientUnit R F w))

theorem rescaledResidueEquiv_apply (η : Ω[PlaneRing R F⁄R]) :
    rescaledResidueEquiv R F h w η = rescaledResidue R F w η := by
  rw [rescaledResidue_eq, LinearMap.smul_apply]
  rfl

theorem rescaledResidueEquiv_symm_one :
    (rescaledResidueEquiv R F h w).symm 1 =
      (↑((quotientUnit R F w)⁻¹) : PlaneRing R F) •
        (PlaneUnimodularResidue.residueEquiv R F h).symm 1 := by
  apply (rescaledResidueEquiv R F h w).injective
  rw [LinearEquiv.apply_symm_apply]
  have hr : residueMap R F ((PlaneUnimodularResidue.residueEquiv R F h).symm 1) = 1 :=
    (PlaneUnimodularResidue.residueEquiv R F h).apply_symm_apply 1
  change 1 = (quotientUnit R F w : PlaneRing R F) * residueMap R F
    ((↑((quotientUnit R F w)⁻¹) : PlaneRing R F) •
      (PlaneUnimodularResidue.residueEquiv R F h).symm 1)
  rw [map_smul, hr, smul_eq_mul, mul_one, (quotientUnit R F w).mul_inv]

/-- Unit rescaling of the actual equation cancels with the actual inverse residue transition. -/
theorem equationAdjunction_independent :
    frameAdjunction R F (rescaledEquationClass R F w)
        ((rescaledResidueEquiv R F h w).symm 1) =
      (PlaneUnimodularResidue.adjunctionEquiv R F hF h).toLinearMap := by
  apply TensorProduct.ext'
  intro t φ
  rw [frameAdjunction_tmul, LinearEquiv.coe_coe, adjunctionEquiv_tmul,
    rescaledEquationClass_eq, map_smul, rescaledResidueEquiv_symm_one, smul_smul]
  congr 1
  change (_ * ((quotientUnit R F w : PlaneRing R F) * _)) *
    ↑((quotientUnit R F w)⁻¹) = _
  calc
    _ = (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
        φ (equationClass R F)) *
        ((quotientUnit R F w : PlaneRing R F) * ↑((quotientUnit R F w)⁻¹)) := by ring
    _ = _ := by rw [(quotientUnit R F w).mul_inv, mul_one]

end ArithCoh.Mumford.PlaneSmoothNormalization
