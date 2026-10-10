module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic

/-! Reconstructed kernel integration foundation, 2026-10-09.
These are new proofs requiring fresh verification. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev KernelJointMeasurable (K : X → Y → ℂ) : Prop :=
  Measurable (Function.uncurry K)

def spatialKernelCompose (μ : Measure X) (K L : X → X → ℂ) (x y : X) : ℂ :=
  ∫ z, K x z * L z y ∂μ

def measureHeatConvolution (μ : Measure X) (K L : ℝ → X → X → ℂ)
    (t : ℝ) (x y : X) : ℂ :=
  ∫ s in Ioo 0 t, spatialKernelCompose μ (K (t - s)) (L s) x y

theorem integrable_mul_of_uniform_bound (μ : Measure X) (f g : X → ℂ)
    (hf : Measurable f) (hg : Integrable g μ) {C : ℝ}
    (hC : ∀ x, ‖f x‖ ≤ C) : Integrable (fun x => f x * g x) μ := by
  apply (hg.norm.const_mul C).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    change ‖f x * g x‖ ≤ C * ‖g x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integrable_prod_of_integral_norm_le (μ : Measure X) (ν : Measure Y)
    [SFinite ν] (f : X × Y → ℂ) (b : X → ℝ)
    (hf : StronglyMeasurable f)
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν)
    (hb : Integrable b μ) (hbound : ∀ᵐ x ∂μ, (∫ y, ‖f (x, y)‖ ∂ν) ≤ b x) :
    Integrable f (μ.prod ν) := by
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  refine ⟨hrow, hb.mono' (hf.norm.integral_prod_right').aestronglyMeasurable ?_⟩
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  exact hx

theorem integral_norm_integral_swap_le (μ : Measure X) (ν : Measure Y)
    [SFinite μ] [SFinite ν] (f : X × Y → ℂ) (hf : Integrable f (μ.prod ν)) :
    (∫ y, ‖∫ x, f (x, y) ∂μ‖ ∂ν) ≤ ∫ x, ∫ y, ‖f (x, y)‖ ∂ν ∂μ := by
  calc
    _ ≤ ∫ y, ∫ x, ‖f (x, y)‖ ∂μ ∂ν :=
      integral_mono hf.integral_prod_right.norm hf.norm.integral_prod_right
        (fun y => norm_integral_le_integral_norm _)
    _ = _ := (integral_integral_swap hf.norm).symm

end ArithCoh.Archimedean
