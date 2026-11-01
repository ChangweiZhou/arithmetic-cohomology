module

public import RequestProject.Archimedean.ChartHeatLocalDefectColumnContinuity
public import RequestProject.Archimedean.ChartHeatLocalDefectColumnTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalDefectColumnContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator

/-! The actual defect columns are jointly measurable in time and source.
On a source region where the cutoff is flat, their genuine separated
kernel estimate gives an integrable half-power L2 column majorant. -/

@[expose] public noncomputable section

open TopologicalSpace Set Filter MeasureTheory Metric
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort.UHG.L
variable {Ω : Opens ℂ} (A H : ℂ → ℝ)
  (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
  (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData A H hA hH hApos hHpos ψ hψ)

local notation "τ" => chartHeatLocalResidualResolventTime A H hA hH hApos hHpos ψ hψ LD
local notation "Fcol" => chartHeatLocalDefectColumn A H hA hH hApos hHpos ψ hψ LD
local notation "F" => chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ

def chartHeatLocalDefectColumnTotal (t : ℝ) (y : ℂ) : ChartL2 :=
  if ht : 0 < t ∧ t ≤ τ then Fcol t ht.1 ht.2 y else 0

theorem chartHeatLocalDefectColumnTotal_pos
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    chartHeatLocalDefectColumnTotal A H hA hH hApos hHpos ψ hψ LD t y = Fcol t ht htτ y :=
  dif_pos ⟨ht,htτ⟩

private theorem stronglyMeasurable_window_columns
    (a : ℝ) (ha : 0 < a) (U : (Ioc 0 a) × ℂ → ChartL2) (hU : Continuous U) :
    StronglyMeasurable (fun p : ℝ × ℂ =>
      if hp : p.1 ∈ Ioc 0 a then U (⟨p.1,hp⟩,p.2) else 0) := by
  classical
  let d : ℝ × ℂ → ℝ := fun p => if p.1 ∈ Ioc 0 a then p.1 else a
  have hd (p : ℝ × ℂ) : d p ∈ Ioc 0 a := by
    dsimp only [d]
    split_ifs with hp
    · exact hp
    · exact ⟨ha,le_rfl⟩
  let ρ : ℝ × ℂ → Ioc 0 a := fun p => ⟨d p,hd p⟩
  have hset : MeasurableSet {p : ℝ × ℂ | p.1 ∈ Ioc 0 a} :=
    measurableSet_Ioc.preimage measurable_fst
  have hdm : Measurable d := Measurable.ite hset measurable_fst measurable_const
  have hρ : Measurable ρ := hdm.subtype_mk
  have hm : StronglyMeasurable (fun p : ℝ × ℂ => U (ρ p,p.2)) :=
    hU.stronglyMeasurable.comp_measurable (hρ.prodMk measurable_snd)
  have hm' : StronglyMeasurable (fun p : ℝ × ℂ =>
      if p.1 ∈ Ioc 0 a then U (ρ p,p.2) else (0 : ChartL2)) :=
    StronglyMeasurable.ite hset hm stronglyMeasurable_const
  convert hm' using 1
  funext p
  by_cases hp : p.1 ∈ Ioc 0 a
  · simp only [dif_pos hp,ρ,d,if_pos hp]
  · simp only [dif_neg hp,if_neg hp]

theorem stronglyMeasurable_chartHeatLocalDefectColumnTotal :
    StronglyMeasurable (fun p : ℝ × ℂ => chartHeatLocalDefectColumnTotal A H hA hH hApos hHpos ψ hψ LD p.1 p.2) := by
  exact stronglyMeasurable_window_columns τ
    (chartHeatLocalResidualResolventTime_pos A H hA hH hApos hHpos ψ hψ LD)
    (fun p : (Ioc 0 τ) × ℂ => Fcol p.1 p.1.property.1 p.1.property.2 p.2)
    (continuous_chartHeatLocalDefectColumn_positive A H hA hH hApos hHpos ψ hψ LD)

theorem exists_chartHeatLocalDefectColumn_halfPower_bound {d : ℝ} (hd : 0 < d) :
    ∃ T > 0, T ≤ τ ∧ ∃ N ≥ 0, ∀ y : ℂ,
      (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ T →
        ‖chartHeatLocalDefectColumnTotal A H hA hH hApos hHpos ψ hψ LD t y‖ ≤ N / Real.sqrt t := by
  obtain ⟨T₀,hT₀,hT₀1,N₀,hN₀,hbound⟩ :=
    exists_chartHeatLocalVolterraMultiplierDefectBound A H hA hH hApos hHpos ψ hψ hd
  let W : ℂ → ℂ := (tsupport ψ).indicator (fun _ => (1 : ℂ))
  have hW : MemLp W 2 (volume : Measure ℂ) :=
    memLp_indicator_const 2 ψ.hasCompactSupport.measurableSet _ (Or.inr ψ.hasCompactSupport.measure_lt_top.ne)
  let w : ChartL2 := hW.toLp W
  refine ⟨min T₀ τ, lt_min hT₀ (chartHeatLocalResidualResolventTime_pos A H hA hH hApos hHpos ψ hψ LD),
    min_le_right _ _, N₀*‖w‖,mul_nonneg hN₀ (norm_nonneg _),?_⟩
  intro y hflat t ht htT
  have htτ : t ≤ τ := htT.trans (min_le_right _ _)
  have htT₀ : t ≤ T₀ := htT.trans (min_le_left _ _)
  rw [chartHeatLocalDefectColumnTotal_pos A H hA hH hApos hHpos ψ hψ LD ht htτ y]
  have hn : ‖Fcol t ht htτ y‖ ≤ ‖((N₀ / Real.sqrt t : ℝ) : ℂ) • w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [chartHeatLocalDefectColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD t ht htτ y,
      Lp.coeFn_smul ((N₀ / Real.sqrt t : ℝ) : ℂ) w,hW.coeFn_toLp] with x hx hsm hw
    change w x = W x at hw
    rw [hx,hsm]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hw]
    by_cases hxs : x ∈ tsupport ψ
    · simp only [W,indicator_of_mem hxs,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hN₀ (Real.sqrt_nonneg _))]
      exact hbound y hflat t ht htT₀ x
    · rw [chartHeatLocalVolterraMultiplierDefect_target_zero A H hA hH hApos hHpos ψ t hxs y]
      simp only [W,indicator_of_notMem hxs,mul_zero,norm_zero,le_refl]
  calc
    _ ≤ ‖((N₀ / Real.sqrt t : ℝ) : ℂ) • w‖ := hn
    _ = (N₀*‖w‖)/Real.sqrt t := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hN₀ (Real.sqrt_nonneg _))]
      ring


/-! ### Hypothesis-form variants (explicit time windows) -/

theorem chartHeatLocalDefectColumn_halfPower_bound_hf {d : ℝ} {T₀ N₀ : ℝ} (hT₀ : 0 < T₀) (hN₀ : 0 ≤ N₀)
    (hbound : ∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ T₀ → ∀ x : ℂ,
      ‖chartHeatLocalVolterraMultiplierDefect A H hA hH hApos hHpos ψ t x y‖ ≤ N₀ / Real.sqrt t) :
    ∃ N ≥ 0, ∀ y : ℂ,
      (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ min T₀ τ →
        ‖chartHeatLocalDefectColumnTotal A H hA hH hApos hHpos ψ hψ LD t y‖ ≤ N / Real.sqrt t := by
  let W : ℂ → ℂ := (tsupport ψ).indicator (fun _ => (1 : ℂ))
  have hW : MemLp W 2 (volume : Measure ℂ) :=
    memLp_indicator_const 2 ψ.hasCompactSupport.measurableSet _ (Or.inr ψ.hasCompactSupport.measure_lt_top.ne)
  let w : ChartL2 := hW.toLp W
  refine ⟨N₀*‖w‖,mul_nonneg hN₀ (norm_nonneg _),?_⟩
  intro y hflat t ht htT
  have htτ : t ≤ τ := htT.trans (min_le_right _ _)
  have htT₀ : t ≤ T₀ := htT.trans (min_le_left _ _)
  rw [chartHeatLocalDefectColumnTotal_pos A H hA hH hApos hHpos ψ hψ LD ht htτ y]
  have hn : ‖Fcol t ht htτ y‖ ≤ ‖((N₀ / Real.sqrt t : ℝ) : ℂ) • w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [chartHeatLocalDefectColumn_ae_eq A H hA hH hApos hHpos ψ hψ LD t ht htτ y,
      Lp.coeFn_smul ((N₀ / Real.sqrt t : ℝ) : ℂ) w,hW.coeFn_toLp] with x hx hsm hw
    change w x = W x at hw
    rw [hx,hsm]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hw]
    by_cases hxs : x ∈ tsupport ψ
    · simp only [W,indicator_of_mem hxs,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hN₀ (Real.sqrt_nonneg _))]
      exact hbound y hflat t ht htT₀ x
    · rw [chartHeatLocalVolterraMultiplierDefect_target_zero A H hA hH hApos hHpos ψ t hxs y]
      simp only [W,indicator_of_notMem hxs,mul_zero,norm_zero,le_refl]
  calc
    _ ≤ ‖((N₀ / Real.sqrt t : ℝ) : ℂ) • w‖ := hn
    _ = (N₀*‖w‖)/Real.sqrt t := by
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hN₀ (Real.sqrt_nonneg _))]
      ring

end ArithCoh.Archimedean.AtlasPort.UHG.L