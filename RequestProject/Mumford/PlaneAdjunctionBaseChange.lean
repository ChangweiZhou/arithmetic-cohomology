module

public import RequestProject.Mumford.PlaneSmoothNormalization
public import RequestProject.Mumford.PlaneResidueBaseChange
public import RequestProject.Mumford.PlaneChartAdjunction

/-!
# Actual adjunction commutes with derivative-chart localization

The determinant comparison sends actual exterior products to their scalar
extensions. The normal comparison sends actual functionals to their scalar
extensions. These comparisons and the genuine tensor base-change map identify
the smooth affine adjunction with the actual derivative-chart adjunction.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.Mumford.PlaneAdjunctionBaseChange

open PlaneSmoothResidue PlaneResidueNaturality

variable (R : Type*) [CommRing R] (F : Ambient R)

local instance : Module (PlaneRing R F) (PlaneRing R F) := Semiring.toModule
local instance : DistribMulAction (PlaneRing R F) (PlaneRing R F) :=
  (Semiring.toModule : Module (PlaneRing R F) (PlaneRing R F)).toDistribMulAction
local instance : MulAction (PlaneRing R F) (PlaneRing R F) := Monoid.toMulAction (PlaneRing R F)
local instance : Module (PlaneRing R F) (DerivativeChart R F) := Algebra.toModule
local instance : Module (DerivativeChart R F) (DerivativeChart R F) := Semiring.toModule
local instance : DistribMulAction (DerivativeChart R F) (DerivativeChart R F) :=
  (Semiring.toModule : Module (DerivativeChart R F) (DerivativeChart R F)).toDistribMulAction
local instance : MulAction (DerivativeChart R F) (DerivativeChart R F) :=
  Monoid.toMulAction (DerivativeChart R F)

section Frame

variable {L : Type*} [AddCommGroup L] [Module (PlaneRing R F) L]

def extendedFrame (e : L ≃ₗ[PlaneRing R F] PlaneRing R F) :
    DerivativeChart R F ⊗[PlaneRing R F] L ≃ₗ[DerivativeChart R F] DerivativeChart R F :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) e).trans
    (TensorProduct.AlgebraTensorModule.rid (PlaneRing R F)
      (DerivativeChart R F) (DerivativeChart R F))

theorem extendedFrame_tmul (e : L ≃ₗ[PlaneRing R F] PlaneRing R F)
    (b : DerivativeChart R F) (x : L) :
    extendedFrame R F e (b ⊗ₜ x) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) (e x) * b := by
  change e x • b = _
  exact Algebra.smul_def (R := PlaneRing R F) (A := DerivativeChart R F) (e x) b

end Frame

section Wedge

variable {A B E : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup E] [Module A E]

theorem determinantFrame_baseChange_wedge (e : Module.Basis (Fin 2) A E) (x y : E) :
    RelativeCanonical.determinantFrame (e.baseChange B)
        (exteriorPower.ιMulti B 2 ![(1 : B) ⊗ₜ[A] x, (1 : B) ⊗ₜ[A] y]) =
      algebraMap A B (RelativeCanonical.determinantFrame e
        (exteriorPower.ιMulti A 2 ![x, y])) := by
  rw [RelativeCanonical.determinantFrame_ιMulti,
    RelativeCanonical.determinantFrame_ιMulti,
    Module.Basis.det_apply, Module.Basis.det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one, map_sub, map_mul]

end Wedge

/-- Scalar extension on the actual top exterior determinant. -/
def determinantBaseChange :
    DerivativeChart R F ⊗[PlaneRing R F] AmbientDeterminant R F ≃ₗ[DerivativeChart R F]
      PlaneChartAdjunction.ChartAmbientDeterminant R F :=
  (extendedFrame R F (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F))).trans
    (RelativeCanonical.determinantFrame (chartFormsBasis R F)).symm

theorem determinantBaseChange_coordinate (b : DerivativeChart R F)
    (t : AmbientDeterminant R F) :
    RelativeCanonical.determinantFrame (chartFormsBasis R F)
        (determinantBaseChange R F (b ⊗ₜ t)) =
      algebraMap (PlaneRing R F) (DerivativeChart R F)
        (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t) * b := by
  rw [determinantBaseChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    extendedFrame_tmul]

theorem chartFormsBasis_repr_tmul (b : DerivativeChart R F) (e : Forms R F) (i : Fin 2) :
    (chartFormsBasis R F).repr (b ⊗ₜ e) i =
      algebraMap (PlaneRing R F) (DerivativeChart R F)
        ((PlaneSmoothResidue.formsBasis R F).repr e i) * b := by
  rw [chartFormsBasis, Module.Basis.baseChange_repr_tmul]
  exact Algebra.smul_def (R := PlaneRing R F) (A := DerivativeChart R F) _ _

/-- This is the genuine exterior comparison, as witnessed on actual wedges. -/
theorem determinantBaseChange_wedge (x y : Forms R F) :
    determinantBaseChange R F
        (1 ⊗ₜ exteriorPower.ιMulti (PlaneRing R F) 2 ![x, y]) =
      exteriorPower.ιMulti (DerivativeChart R F) 2 ![1 ⊗ₜ x, 1 ⊗ₜ y] := by
  apply (RelativeCanonical.determinantFrame (chartFormsBasis R F)).injective
  rw [determinantBaseChange_coordinate, mul_one]
  exact (determinantFrame_baseChange_wedge (B := DerivativeChart R F)
    (PlaneSmoothResidue.formsBasis R F) x y).symm

variable (hF : F ∈ nonZeroDivisors (Ambient R))

/-- Scalar extension on the actual conormal dual, with its actual evaluation frame. -/
def normalBaseChange :
    DerivativeChart R F ⊗[PlaneRing R F]
      Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent ≃ₗ[DerivativeChart R F]
        Module.Dual (DerivativeChart R F) (PlaneChartAdjunction.ChartConormal R F) :=
  (extendedFrame R F (PrincipalConormalFrame.normalFrame F hF)).trans
    (PlaneChartAdjunction.normalFrame R F hF).symm

theorem normalBaseChange_equation (b : DerivativeChart R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    normalBaseChange R F hF (b ⊗ₜ φ) (PlaneChartAdjunction.chartEquationClass R F) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) (φ (equationClass R F)) * b := by
  calc
    _ = PlaneChartAdjunction.normalFrame R F hF
        (normalBaseChange R F hF (b ⊗ₜ φ)) :=
      (PlaneChartAdjunction.normalFrame_apply R F hF _).symm
    _ = _ := by
      rw [normalBaseChange, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        extendedFrame_tmul, PrincipalConormalFrame.normalFrame_apply]
      rfl

/-- Actual tensor distribution and the two geometric scalar-extension maps. -/
def adjunctionInputBaseChange :
    DerivativeChart R F ⊗[PlaneRing R F]
      (AmbientDeterminant R F ⊗[PlaneRing R F]
        Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) ≃ₗ[DerivativeChart R F]
      PlaneChartAdjunction.ChartAmbientDeterminant R F ⊗[DerivativeChart R F]
        Module.Dual (DerivativeChart R F) (PlaneChartAdjunction.ChartConormal R F) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange (PlaneRing R F)
    (DerivativeChart R F) (AmbientDeterminant R F)
    (Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent)).trans
      (TensorProduct.congr (determinantBaseChange R F) (normalBaseChange R F hF))

theorem adjunctionInputBaseChange_tmul (b : DerivativeChart R F)
    (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    adjunctionInputBaseChange R F hF (b ⊗ₜ (t ⊗ₜ φ)) =
      determinantBaseChange R F (b ⊗ₜ t) ⊗ₜ normalBaseChange R F hF (1 ⊗ₜ φ) := rfl

variable (h : PlaneUnimodularResidue.BezoutGradient R F)

theorem chartResidue_adjunction_tmul
    (t : PlaneChartAdjunction.ChartAmbientDeterminant R F)
    (φ : Module.Dual (DerivativeChart R F) (PlaneChartAdjunction.ChartConormal R F)) :
    chartResidueEquiv R F (PlaneChartAdjunction.adjunctionEquiv R F hF (t ⊗ₜ φ)) =
      RelativeCanonical.determinantFrame (chartFormsBasis R F) t *
        φ (PlaneChartAdjunction.chartEquationClass R F) := by
  change chartResidueEquiv R F ((chartResidueEquiv R F).symm
    (RelativeCanonical.determinantFrame (chartFormsBasis R F) t *
      PlaneChartAdjunction.normalFrame R F hF φ)) = _
  rw [LinearEquiv.apply_symm_apply, PlaneChartAdjunction.normalFrame_apply]

theorem affineResidue_adjunction_tmul (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    residueMap R F (PlaneUnimodularResidue.adjunctionEquiv R F hF h (t ⊗ₜ φ)) =
      RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
        φ (equationClass R F) := by
  change PlaneUnimodularResidue.residueEquiv R F h
    ((PlaneUnimodularResidue.residueEquiv R F h).symm
      (RelativeCanonical.determinantFrame (PlaneSmoothResidue.formsBasis R F) t *
        PrincipalConormalFrame.normalFrame F hF φ)) = _
  rw [LinearEquiv.apply_symm_apply, PrincipalConormalFrame.normalFrame_apply]
  rfl

theorem chartResidue_differentials_tmul (b : DerivativeChart R F)
    (η : Ω[PlaneRing R F⁄R]) :
    chartResidueMap R F (chartDifferentials R F (b ⊗ₜ η)) =
      algebraMap (PlaneRing R F) (DerivativeChart R F) (residueMap R F η) * b := by
  have hr := LinearMap.congr_fun (PlaneResidueBaseChange.chartResidueMap_baseChange R F)
    (b ⊗ₜ η)
  change chartResidueMap R F (chartDifferentials R F (b ⊗ₜ η)) =
    PlaneResidueBaseChange.extendedResidue R F (b ⊗ₜ η) at hr
  rw [hr, PlaneResidueBaseChange.extendedResidue_tmul]
  exact Algebra.smul_def (R := PlaneRing R F) (A := DerivativeChart R F) _ _

theorem adjunction_baseChange_tmul (b : DerivativeChart R F)
    (t : AmbientDeterminant R F)
    (φ : Module.Dual (PlaneRing R F) (EquationIdeal R F).Cotangent) :
    PlaneChartAdjunction.adjunctionEquiv R F hF
        (adjunctionInputBaseChange R F hF (b ⊗ₜ (t ⊗ₜ φ))) =
      chartDifferentials R F
        (b ⊗ₜ PlaneUnimodularResidue.adjunctionEquiv R F hF h (t ⊗ₜ φ)) := by
  apply (chartResidueEquiv R F).injective
  rw [adjunctionInputBaseChange_tmul, chartResidue_adjunction_tmul,
    determinantBaseChange_coordinate, normalBaseChange_equation, mul_one]
  change _ = chartResidueMap R F (chartDifferentials R F
    (b ⊗ₜ PlaneUnimodularResidue.adjunctionEquiv R F hF h (t ⊗ₜ φ)))
  rw [chartResidue_differentials_tmul, affineResidue_adjunction_tmul, map_mul]
  exact mul_right_comm _ _ _

section TensorExt

variable {A B M N P : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P] [Module B P] [IsScalarTower A B P]

theorem tensorTriple_ext (f g : B ⊗[A] (M ⊗[A] N) →ₗ[B] P)
    (hfg : ∀ b m n, f (b ⊗ₜ (m ⊗ₜ n)) = g (b ⊗ₜ (m ⊗ₜ n))) : f = g := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro b z
  induction z using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | tmul m n => exact hfg b m n
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]

end TensorExt

/-- The actual localized adjunction equals extension of the actual affine adjunction. -/
theorem adjunction_baseChange :
    (PlaneChartAdjunction.adjunctionEquiv R F hF).toLinearMap.comp
        (adjunctionInputBaseChange R F hF).toLinearMap =
      (chartDifferentials R F).toLinearMap.comp
        (TensorProduct.AlgebraTensorModule.lTensor (DerivativeChart R F)
          (DerivativeChart R F)
          (PlaneUnimodularResidue.adjunctionEquiv R F hF h).toLinearMap) := by
  apply tensorTriple_ext
  intro b t φ
  exact adjunction_baseChange_tmul R F hF h b t φ

end ArithCoh.Mumford.PlaneAdjunctionBaseChange
