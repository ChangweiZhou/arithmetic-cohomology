import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace ArithCoh.Parshin.HodgePatch

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- The actual integral Gram matrix, conjugate-linear in the first index. -/
def integralGram (μ : Measure X) (f : ι → X → ℂ) : Matrix ι ι ℂ :=
  fun i j => ∫ x, star (f i x) * f j x ∂μ

/-- Evaluation columns at an ordered tuple of points. -/
def evaluationMatrix (f : ι → X → ℂ) (x : ι → X) : Matrix ι ι ℂ :=
  fun i j => f i (x j)

/-- A finite algebraic identity underlying Andréief's formula. -/
theorem signed_double_sum (G : Matrix ι ι ℂ) :
    (∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
        ∏ i, G (σ i) (τ i)) = (Fintype.card (Equiv.Perm ι) : ℂ) * G.det := by
  have inner (σ : Equiv.Perm ι) :
      (∑ τ : Equiv.Perm ι, (Equiv.Perm.sign τ : ℂ) * ∏ i, G (σ i) (τ i)) =
        (Equiv.Perm.sign σ : ℂ) * G.det := by
    calc
      _ = ((G.submatrix σ id).transpose).det := by
        simp only [Matrix.det_apply', Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
      _ = _ := by rw [Matrix.det_transpose, Matrix.det_permute]
  calc
    _ = ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ((Equiv.Perm.sign σ : ℂ) * G.det) := by
      simp_rw [mul_assoc, ← Finset.mul_sum, inner]
    _ = ∑ _σ : Equiv.Perm ι, G.det := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← mul_assoc]
      simp [← Int.cast_mul]
    _ = _ := by simp

/-- Expansion into products of one-coordinate integrable functions. -/
theorem evaluation_density_expansion (f : ι → X → ℂ) (x : ι → X) :
    star (evaluationMatrix f x).det * (evaluationMatrix f x).det =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          ∏ i, (star (f (σ i) (x i)) * f (τ i) (x i)) := by
  rw [Matrix.det_apply']
  simp_rw [star_sum, star_mul', star_prod, star_intCast]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [evaluationMatrix, Finset.prod_mul_distrib]
  ring

/-- Integrability is derived from the pairwise products on the original space. -/
theorem integrable_evaluation_density (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x) * f j x) μ) :
    Integrable (fun x => star (evaluationMatrix f x).det * (evaluationMatrix f x).det)
      (Measure.pi (fun _ : ι => μ)) := by
  simp_rw [evaluation_density_expansion]
  apply integrable_finset_sum
  intro σ _
  apply integrable_finset_sum
  intro τ _
  exact (Integrable.fintype_prod (fun i => hf (σ i) (τ i))).const_mul _

/-- Andréief's identity for any finite number of functions. Neither a determinant
identity nor product-integral factorization is supplied as a hypothesis. -/
theorem andreief (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x) * f j x) μ) :
    (∫ x, star (evaluationMatrix f x).det * (evaluationMatrix f x).det
      ∂Measure.pi (fun _ : ι => μ)) =
        (Fintype.card (Equiv.Perm ι) : ℂ) * (integralGram μ f).det := by
  simp_rw [evaluation_density_expansion]
  rw [integral_finset_sum]
  · have hinner (σ : Equiv.Perm ι) :
        (∫ x, ∑ τ : Equiv.Perm ι,
          (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
            ∏ i, (star (f (σ i) (x i)) * f (τ i) (x i))
          ∂Measure.pi (fun _ : ι => μ)) =
        ∑ τ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          ∏ i, integralGram μ f (σ i) (τ i) := by
      rw [integral_finset_sum _ (fun τ _ =>
        (Integrable.fintype_prod (fun i => hf (σ i) (τ i))).const_mul _)]
      simp_rw [integral_const_mul]
      apply Finset.sum_congr rfl
      intro τ _
      congr 1
      exact integral_fintype_prod_eq_prod (fun i x => star (f (σ i) x) * f (τ i) x)
    simp_rw [hinner]
    exact signed_double_sum (integralGram μ f)
  · intro σ _
    apply integrable_finset_sum
    intro τ _
    exact (Integrable.fintype_prod (fun i => hf (σ i) (τ i))).const_mul _

/-- The real nonnegative density version of Andréief. -/
theorem andreief_norm (μ : Measure X) [SigmaFinite μ] (f : ι → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x) * f j x) μ) :
    (∫ x, ‖(evaluationMatrix f x).det‖^2 ∂Measure.pi (fun _ : ι => μ)) =
      (Fintype.card (Equiv.Perm ι) : ℝ) * (integralGram μ f).det.re := by
  have h : (∫ x, (star (evaluationMatrix f x).det * (evaluationMatrix f x).det).re
      ∂Measure.pi (fun _ : ι => μ)) =
    (∫ x, star (evaluationMatrix f x).det * (evaluationMatrix f x).det
      ∂Measure.pi (fun _ : ι => μ)).re :=
    integral_re (integrable_evaluation_density μ f hf)
  have point (z : ℂ) : (star z*z).re = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
  simp_rw [point] at h
  rw [andreief μ f hf] at h
  simpa using h

theorem integrable_norm_evaluation_density (μ : Measure X) [SigmaFinite μ]
    (f : ι → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x) * f j x) μ) :
    Integrable (fun x => ‖(evaluationMatrix f x).det‖^2)
      (Measure.pi (fun _ : ι => μ)) := by
  have h := (integrable_evaluation_density μ f hf).re
  have point (z : ℂ) : (star z*z).re = ‖z‖^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
  change Integrable (fun x => (star (evaluationMatrix f x).det *
    (evaluationMatrix f x).det).re) (Measure.pi (fun _ : ι => μ)) at h
  simpa only [point] using h

/-- A measured patch in the product space gives a certified lower bound for the
actual integral Gram determinant. Integrability comes from pairwise products. -/
theorem gram_lower_from_product_patch (μ : Measure X) [IsFiniteMeasure μ]
    (f : ι → X → ℂ)
    (hf : ∀ i j, Integrable (fun x => star (f i x) * f j x) μ)
    (s : Set (ι → X)) (hs : MeasurableSet s) {A : ℝ} (hA : 0 ≤ A)
    (hdet : ∀ x ∈ s, A ≤ ‖(evaluationMatrix f x).det‖) :
    A^2 * (Measure.pi (fun _ : ι => μ)).real s ≤
      (Fintype.card (Equiv.Perm ι) : ℝ) * (integralGram μ f).det.re := by
  let ν := Measure.pi (fun _ : ι => μ)
  have hi := integrable_norm_evaluation_density μ f hf
  calc
    _ = ∫ _x in s, A^2 ∂ν := by simp [ν, mul_comm]
    _ ≤ ∫ x in s, ‖(evaluationMatrix f x).det‖^2 ∂ν := by
      apply setIntegral_mono_on (integrable_const _).restrict hi.restrict hs
      intro x hx
      exact pow_le_pow_left₀ hA (hdet x hx) 2
    _ ≤ ∫ x, ‖(evaluationMatrix f x).det‖^2 ∂ν :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
    _ = _ := andreief_norm μ f hf

end ArithCoh.Parshin.HodgePatch
