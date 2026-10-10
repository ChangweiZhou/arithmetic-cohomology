module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-! A finite-support scalar bound identifies the representative of a
Bochner L2 column integral. The scalar row and test-product integrability
are derived from the bound, so no continuous point evaluation is used. -/

@[expose] public noncomputable section

open Set Filter MeasureTheory

namespace ArithCoh.Archimedean

theorem finiteSupportL2_integral_columns_ae
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) (ν : Measure X) [SFinite μ] [SFinite ν]
    (F : Y → Lp ℂ 2 ν) (k : Y → X → ℂ) (D : Set X)
    (hD : MeasurableSet D) (hfinite : ν D ≠ ⊤)
    (hF : Integrable F μ)
    (hcol : ∀ᵐ y ∂μ, (F y : X → ℂ) =ᵐ[ν] k y)
    (hk : StronglyMeasurable (Function.uncurry k))
    (b : Y → ℝ) (hb : Integrable b μ) (hb0 : ∀ᵐ y ∂μ, 0 ≤ b y)
    (hbound : ∀ᵐ y ∂μ, ∀ x, ‖k y x‖ ≤ b y)
    (hzero : ∀ᵐ y ∂μ, ∀ x, x ∉ D → k y x = 0) :
    (fun x : X => (∫ y, F y ∂μ : Lp ℂ 2 ν) x) =ᵐ[ν] fun x => ∫ y, k y x ∂μ := by
  let B : ℝ := ∫ y, b y ∂μ
  have hB : 0 ≤ B := integral_nonneg_of_ae hb0
  let G : X → ℂ := fun x => ∫ y, k y x ∂μ
  have hGm : StronglyMeasurable G := hk.integral_prod_left
  have hGbound (x : X) : ‖G x‖ ≤ B :=
    norm_integral_le_of_norm_le hb (hbound.mono fun y hy => hy x)
  have hGzero (x : X) (hx : x ∉ D) : G x = 0 :=
    integral_eq_zero_of_ae (hzero.mono fun y hy => hy x hx)
  let W : X → ℂ := D.indicator (fun _ => (B : ℂ))
  have hW : MemLp W 2 ν := memLp_indicator_const 2 hD _ (Or.inr hfinite)
  have hG : MemLp G 2 ν := by
    apply hW.of_le hGm.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ D
      · simpa only [W,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hB]
          using hGbound x
      · simp only [W,indicator_of_notMem hx,hGzero x hx,norm_zero,le_refl]
  let g : Lp ℂ 2 ν := hG.toLp G
  have hg : (g : X → ℂ) =ᵐ[ν] G := hG.coeFn_toLp
  have hrow (x : X) : Integrable (fun y => k y x) μ :=
    hb.mono' (hk.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (hbound.mono fun y hy => hy x)
  have htest (v : Lp ℂ 2 ν) :
      Integrable (fun p : Y × X => inner ℂ (v p.2) (k p.1 p.2)) (μ.prod ν) := by
    letI : IsFiniteMeasure (ν.restrict D) := isFiniteMeasure_restrict.mpr hfinite
    have hvi : Integrable (D.indicator (fun x => ‖v x‖)) ν := by
      apply (integrable_indicator_iff hD).mpr
      exact MemLp.integrable (by norm_num) ((Lp.memLp v).restrict D).norm
    have hm : StronglyMeasurable (fun p : Y × X => inner ℂ (v p.2) (k p.1 p.2)) :=
      ((Lp.stronglyMeasurable v).comp_measurable measurable_snd).inner hk
    apply (hb.mul_prod hvi).mono' hm.aestronglyMeasurable
    have hp := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hbound
    have hz := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hzero
    filter_upwards [hp,hz] with p hp hz
    by_cases hx : p.2 ∈ D
    · rw [indicator_of_mem hx]
      calc
        _ ≤ ‖v p.2‖ * ‖k p.1 p.2‖ := norm_inner_le_norm _ _
        _ ≤ ‖v p.2‖ * b p.1 := mul_le_mul_of_nonneg_left (hp p.2) (norm_nonneg _)
        _ = _ := mul_comm _ _
    · simp only [hz p.2 hx,inner_zero_right,norm_zero,indicator_of_notMem hx,mul_zero,le_refl]
  have heq : (∫ y, F y ∂μ) = g := by
    apply ext_inner_left ℂ
    intro v
    calc
      inner ℂ v (∫ y, F y ∂μ) = ∫ y, inner ℂ v (F y) ∂μ := (integral_inner hF v).symm
      _ = ∫ y, ∫ x, inner ℂ (v x) (k y x) ∂ν ∂μ := by
        apply integral_congr_ae
        filter_upwards [hcol] with y hy
        rw [L2.inner_def]
        apply integral_congr_ae
        exact hy.mono fun x hx => by
          change inner ℂ (v x) (F y x) = inner ℂ (v x) (k y x)
          rw [hx]
      _ = ∫ x, ∫ y, inner ℂ (v x) (k y x) ∂μ ∂ν := integral_integral_swap (htest v)
      _ = inner ℂ v g := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx]
        exact integral_inner (hrow x) (v x)
  rw [heq]
  exact hg

end ArithCoh.Archimedean
