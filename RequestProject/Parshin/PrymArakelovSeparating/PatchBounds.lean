import RequestProject.Parshin.PrymArakelovSeparating.GramBounds
import RequestProject.Parshin.PrymBoundaryAnalytic.ThickGram
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option autoImplicit false
noncomputable section
open scoped ComplexOrder MatrixOrder
open Matrix Filter Topology MeasureTheory
namespace ArithCoh.Parshin.PrymArakelovSeparating
open ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Patch Gram positivity comes from actual integrals of squared linear combinations. -/
theorem patch_gram_quadratic_integral {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) (f : Fin d → Z → ℂ)
    (hpair : ∀ i j, Integrable (fun z => star (f i z) * f j z) μ)
    (x : Fin d → ℂ) :
    star x ⬝ᵥ (patchGram μ f *ᵥ x) =
      ∫ z, star (∑ i, f i z * x i) * (∑ i, f i z * x i) ∂μ := by
  have hterm i j : Integrable
      (fun z => star (x i) * (star (f i z) * f j z) * x j) μ :=
    ((hpair i j).const_mul _).mul_const _
  calc
    _ = ∑ i, ∑ j, ∫ z, star (x i) * (star (f i z) * f j z) * x j ∂μ := by
      simp only [dotProduct, Matrix.mulVec, patchGram, Pi.star_apply,
        Finset.mul_sum, integral_const_mul, integral_mul_const]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∫ z, ∑ i, ∑ j, star (x i) * (star (f i z) * f j z) * x j ∂μ := by
      rw [integral_finset_sum Finset.univ (fun i _ =>
        integrable_finset_sum Finset.univ (fun j _ => hterm i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finset_sum Finset.univ (fun j _ => hterm i j)).symm
    _ = _ := by
      congr 1
      funext z
      simp only [star_sum, StarMul.star_mul, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Integral Gram matrices are positive semidefinite, with integrability supplied by sections. -/
theorem patch_gram_posSemidef {Z : Type*} [MeasurableSpace Z] {d : ℕ}
    (μ : Measure Z) (f : Fin d → Z → ℂ)
    (hpair : ∀ i j, Integrable (fun z => star (f i z) * f j z) μ) :
    (patchGram μ f).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, patchGram]
    calc
      star (∫ z, star (f j z) * f i z ∂μ) =
          ∫ z, star (star (f j z) * f i z) ∂μ := by
        exact (integral_conj (𝕜 := ℂ)).symm
      _ = _ := by
        congr 1
        funext z
        simp [StarMul.star_mul, mul_comm]
  · intro x
    rw [patch_gram_quadratic_integral μ f hpair x]
    have hpoint (z : Z) :
        star (∑ i, f i z * x i) * (∑ i, f i z * x i) =
          RCLike.ofReal (‖∑ i, f i z * x i‖ ^ 2) := by
      simpa only [RCLike.star_def, ← RCLike.ofReal_pow] using RCLike.conj_mul (∑ i, f i z * x i)
    simp_rw [hpoint]
    rw [integral_ofReal]
    exact RCLike.ofReal_nonneg.mpr (integral_nonneg (fun z => sq_nonneg _))

/-- Convergence of actual measurable bounded patch sections produces a lower Gram bound. -/
theorem finite_patch_sections_lower {X Z : Type*} [MeasurableSpace Z] {d k : ℕ}
    {l : Filter X} [l.IsCountablyGenerated]
    (μ : Fin k → Measure Z) (hfinite : ∀ a, IsFiniteMeasure (μ a))
    (f : X → Fin k → Fin d → Z → ℂ) (f₀ : Fin k → Fin d → Z → ℂ) (M : Fin k → ℝ)
    (hmeas : ∀ a, ∀ᶠ x in l, ∀ i, AEStronglyMeasurable (f x a i) (μ a))
    (hbound : ∀ a, ∀ᶠ x in l, ∀ i, ∀ᵐ z ∂μ a, ‖f x a i z‖ ≤ M a)
    (hpoint : ∀ a i, ∀ᵐ z ∂μ a, Tendsto (fun x => f x a i z) l (𝓝 (f₀ a i z)))
    (hindependent : (finitePatchGram μ f₀).PosDef) :
    ∃ c > 0, ∀ᶠ x in l, scalarGram c ≤ finitePatchGram μ (f x) := by
  have hpair : ∀ a, ∀ᶠ x in l, ∀ i j,
      Integrable (fun z => star (f x a i z) * f x a j z) (μ a) := by
    intro a
    letI := hfinite a
    filter_upwards [hmeas a, hbound a] with x hm hb
    intro i j
    apply Integrable.of_bound ((hm i).star.mul (hm j)) ((M a)^2)
    filter_upwards [hb i, hb j] with z hi hj
    change ‖star (f x a i z) * f x a j z‖ ≤ _
    rw [norm_mul, norm_star]
    simpa only [pow_two] using mul_le_mul hi hj (norm_nonneg (f x a j z))
      ((norm_nonneg (f x a i z)).trans hi)
  have hp : ∀ᶠ x in l, (finitePatchGram μ (f x)).PosSemidef := by
    have hall := (Filter.eventually_all).mpr hpair
    filter_upwards [hall] with x hx
    unfold finitePatchGram
    exact (Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) =>
      (patch_gram_posSemidef (μ a) (f x a) (hx a)).nonneg)).posSemidef
  exact positive_patch_limit_lower
    (finitePatchGram_tendsto μ hfinite f f₀ M hmeas hbound hpoint) hindependent hp

end ArithCoh.Parshin.PrymArakelovSeparating
