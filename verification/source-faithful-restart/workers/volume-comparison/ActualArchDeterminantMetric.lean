import ActualArchimedeanCAF
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Actual complex top-exterior determinant line and metric

IUT III Remark3.9.5(vii), Ob3 requires actual determinant lines and their
metrics, normalized relative to the structure-sheaf line. Here E is a genuine
finite-dimensional complex space, b an actual basis, and e an actual complex
linear equivalence. The determinant line is literally its top exterior power;
its metric is pulled back along the actual basis determinant coordinate.
We prove the induced map scales this metric by |det(e)|, and construct the
inverse-determinant object in the genuine complex arithmetic Frobenioid.
No formal hull, source tensor decomposition, Θ-derived family or bound is
postulated. Its application to the prescribed arch tensor/hull family still
requires that family's actual complex space, basis and determinant map.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualArchDeterminantMetric

open CategoryTheory Iut.Frobenioid MeasureTheory Module

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

abbrev DetLine := ⋀[ℂ]^(Module.finrank ℂ E) E

def determinantCoordinate (b : Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    DetLine (E := E) →ₗ[ℂ] ℂ := exteriorPower.alternatingMapLinearEquiv b.det

theorem determinantCoordinate_surjective
    (b : Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    Function.Surjective (determinantCoordinate b) := by
  intro z
  refine ⟨z • exteriorPower.ιMulti ℂ (Module.finrank ℂ E) b, ?_⟩
  rw [map_smul]
  simp only [determinantCoordinate, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    b.det_self, smul_eq_mul, mul_one]

theorem determinantCoordinate_bijective
    (b : Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    Function.Bijective (determinantCoordinate b) := by
  have hdim : Module.finrank ℂ (DetLine (E := E)) = Module.finrank ℂ ℂ := by
    simp [DetLine, exteriorPower.finrank_eq]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr
    (determinantCoordinate_surjective b), determinantCoordinate_surjective b⟩

/-- The actual top exterior line, in an actual determinant coordinate. -/
def determinantLineEquiv (b : Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    DetLine (E := E) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (determinantCoordinate b) (determinantCoordinate_bijective b)

def lineMetric (b : Basis (Fin (Module.finrank ℂ E)) ℂ E) (x : DetLine (E := E)) : ℝ :=
  ‖determinantCoordinate b x‖

theorem lineMetric_eq_zero_iff (b : Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (x : DetLine (E := E)) : lineMetric b x = 0 ↔ x = 0 := by
  rw [lineMetric, norm_eq_zero]
  exact (determinantCoordinate_bijective b).injective.eq_iff' (map_zero _)

def determinantLineMap (e : E ≃ₗ[ℂ] E) : DetLine (E := E) →ₗ[ℂ] DetLine (E := E) :=
  exteriorPower.map (Module.finrank ℂ E) e.toLinearMap

/-- Transformation law on the WHOLE actual exterior line, not assigned scalar data. -/
theorem determinantCoordinate_map (b : Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (e : E ≃ₗ[ℂ] E) :
    (determinantCoordinate b).comp (determinantLineMap e) =
      (LinearMap.det e.toLinearMap) • determinantCoordinate b := by
  apply exteriorPower.linearMap_ext
  ext v
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.coe_comp, Function.comp_apply,
    determinantLineMap, exteriorPower.map_apply_ιMulti, determinantCoordinate,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, LinearMap.smul_apply,
    smul_eq_mul]
  exact b.det_comp e.toLinearMap v

/-- The actual metric scales by the ordinary complex determinant's norm. -/
theorem lineMetric_map (b : Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (e : E ≃ₗ[ℂ] E) (x : DetLine (E := E)) :
    lineMetric b (determinantLineMap e x) =
      ‖LinearMap.det e.toLinearMap‖ * lineMetric b x := by
  have h := congrArg (fun f : DetLine (E := E) →ₗ[ℂ] ℂ => f x)
    (determinantCoordinate_map b e)
  change ‖determinantCoordinate b (determinantLineMap e x)‖ = _
  rw [show determinantCoordinate b (determinantLineMap e x) =
    LinearMap.det e.toLinearMap * determinantCoordinate b x from h]
  exact norm_mul _ _

/-- Literal inverse determinant line coefficient, retaining the actual determinant map. -/
def inverseDeterminantObject (e : E ≃ₗ[ℂ] E) : ActualArchimedeanCAF.Frobenioid :=
  ⟨pt, ActualArchimedeanCAF.ord (Additive.ofMul ((LinearEquiv.det e)⁻¹))⟩

theorem inverseDeterminantObject_divisor (e : E ≃ₗ[ℂ] E) :
    ((inverseDeterminantObject e).α : ℝ) = Real.log ‖LinearMap.det e.toLinearMap‖ := by
  change -Real.log ‖(((LinearEquiv.det e)⁻¹ : ℂˣ) : ℂ)‖ = _
  rw [Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, neg_neg]
  rw [LinearEquiv.coe_det]

/-- Real Haar change and complex determinant metrics have the correct factor2. -/
theorem real_determinant (e : E ≃ₗ[ℂ] E) :
    LinearMap.det (e.toLinearMap.restrictScalars ℝ) =
      ‖LinearMap.det e.toLinearMap‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

section Measure
variable [MeasurableSpace E] [BorelSpace E]

/-- Actual Haar measure, with |det_R| = |det_C|² derived rather than assumed. -/
theorem map_haar_eq_complex_determinant (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : E ≃ₗ[ℂ] E) :
    Measure.map e μ = ENNReal.ofReal ((‖LinearMap.det e.toLinearMap‖ ^ 2)⁻¹) • μ := by
  have hr : LinearMap.det (e.toLinearMap.restrictScalars ℝ) ≠ 0 := by
    rw [real_determinant]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr e.isUnit_det'.ne_zero)
  have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar μ hr
  rw [real_determinant, abs_inv, abs_of_nonneg (sq_nonneg _)] at hm
  exact hm
end Measure

end Iut.SourceFaithful.ActualArchDeterminantMetric
