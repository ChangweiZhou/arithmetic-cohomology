module

public import RequestProject.Archimedean.ChartComplexCutoff
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Multiplication by the actual target and source cutoffs on plane L2.
This is the initial multiplier on an arbitrary chart-array input. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ} (ψ χ : 𝓓(Ω, ℝ))
  (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)

include hψ hχ

theorem chartCutoffProduct_norm_le (x : ℂ) :
    ‖(ψ x : ℂ) * (χ x : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real]
  exact (mul_le_mul (hψ x) (hχ x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem chartCutoffL2Multiplier_memLp (f : Lp ℂ 2 (volume : Measure ℂ)) :
    MemLp (fun x => (ψ x : ℂ) * (χ x : ℂ) * f x) 2 (volume : Measure ℂ) := by
  apply (Lp.memLp f).of_le
    (((postcompComplex ψ).contDiff.continuous.measurable.mul
      (postcompComplex χ).contDiff.continuous.measurable).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
  exact Eventually.of_forall (fun x => by
    change ‖(ψ x : ℂ) * (χ x : ℂ) * f x‖ ≤ ‖f x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (chartCutoffProduct_norm_le ψ χ hψ hχ x))

def chartCutoffL2MultiplierValue (f : Lp ℂ 2 (volume : Measure ℂ)) :
    Lp ℂ 2 (volume : Measure ℂ) :=
  (chartCutoffL2Multiplier_memLp ψ χ hψ hχ f).toLp
    (fun x => (ψ x : ℂ) * (χ x : ℂ) * f x)

theorem chartCutoffL2MultiplierValue_ae_eq (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartCutoffL2MultiplierValue ψ χ hψ hχ f : ℂ → ℂ) =ᵐ[volume]
      fun x => (ψ x : ℂ) * (χ x : ℂ) * f x :=
  (chartCutoffL2Multiplier_memLp ψ χ hψ hχ f).coeFn_toLp

theorem chartCutoffL2MultiplierValue_norm_le (f : Lp ℂ 2 (volume : Measure ℂ)) :
    ‖chartCutoffL2MultiplierValue ψ χ hψ hχ f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ f] with x hx
  rw [hx, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (chartCutoffProduct_norm_le ψ χ hψ hχ x)

def chartCutoffL2Multiplier :
    Lp ℂ 2 (volume : Measure ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℂ) :=
  ({ toFun := chartCutoffL2MultiplierValue ψ χ hψ hχ
     map_add' := by
       intro f g
       apply Lp.ext
       filter_upwards [chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ (f + g),
         chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ f,
         chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ g, Lp.coeFn_add f g,
         Lp.coeFn_add (chartCutoffL2MultiplierValue ψ χ hψ hχ f)
           (chartCutoffL2MultiplierValue ψ χ hψ hχ g)] with x hfg hf hg hadd hout
       simp only [hfg, hout, Pi.add_apply, hf, hg, hadd, mul_add]
     map_smul' := by
       intro c f
       change chartCutoffL2MultiplierValue ψ χ hψ hχ (c • f) =
         c • chartCutoffL2MultiplierValue ψ χ hψ hχ f
       apply Lp.ext
       filter_upwards [chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ (c • f),
         chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ f, Lp.coeFn_smul c f,
         Lp.coeFn_smul c (chartCutoffL2MultiplierValue ψ χ hψ hχ f)] with x hcf hf hsm hout
       simp only [hcf, hout, Pi.smul_apply, smul_eq_mul, hf, hsm]
       ring } : Lp ℂ 2 (volume : Measure ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℂ)).mkContinuous 1
    (fun f => by simpa only [one_mul] using chartCutoffL2MultiplierValue_norm_le ψ χ hψ hχ f)

theorem chartCutoffL2Multiplier_ae_eq (f : Lp ℂ 2 (volume : Measure ℂ)) :
    (chartCutoffL2Multiplier ψ χ hψ hχ f : ℂ → ℂ) =ᵐ[volume]
      fun x => (ψ x : ℂ) * (χ x : ℂ) * f x :=
  chartCutoffL2MultiplierValue_ae_eq ψ χ hψ hχ f

theorem chartCutoffL2Multiplier_norm_le : ‖chartCutoffL2Multiplier ψ χ hψ hχ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun f => by simpa only [one_mul] using chartCutoffL2MultiplierValue_norm_le ψ χ hψ hχ f)

theorem chartCutoffL2Multiplier_eq_self_of_support
    (f : Lp ℂ 2 (volume : Measure ℂ)) (S : Set ℂ)
    (hf : ∀ᵐ x ∂volume, x ∉ S → f x = 0)
    (hψone : ∀ x ∈ S, ψ x = 1) (hχone : ∀ x ∈ S, χ x = 1) :
    chartCutoffL2Multiplier ψ χ hψ hχ f = f := by
  apply Lp.ext
  filter_upwards [chartCutoffL2Multiplier_ae_eq ψ χ hψ hχ f, hf] with x hx hfx
  rw [hx]
  by_cases hs : x ∈ S
  · simp only [hψone x hs, hχone x hs, Complex.ofReal_one, one_mul]
  · simp only [hfx hs, mul_zero]

end ArithCoh.Archimedean
