module

public import RequestProject.Archimedean.ChartHeatLocalDefectColumnTime
public import RequestProject.Archimedean.ComplexFibreFrozenResidualOperator
public import RequestProject.Archimedean.ComplexFibreIntegratedSpectralHeat
public import RequestProject.Archimedean.ComplexFibreReceivedLocalDefectHeatFubini
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalDefectColumnContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalDefectColumnTime
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalDefectColumns
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator

/-! Absolute time/source Bochner Fubini for the actual local defect forcing.
The source region is genuinely flat for the cutoff. Its constructed
half-power column estimate and the original heat contraction supply every
integrability premise. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

private theorem receivedDefect_shift_stronglyMeasurable
    {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (E : ℝ → Z →L[ℂ] Z) (hE : ∀ w : Z, Continuous (fun r : ℝ => E r w))
    (R₁ : Y →L[ℂ] Z) (f : ℝ × ℂ → Y) (hf : StronglyMeasurable f) (t : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℂ => E (t-p.1) (R₁ (f p))) := by
  have hRf : StronglyMeasurable (fun p : ℝ × ℂ => R₁ (f p)) :=
    R₁.continuous.comp_stronglyMeasurable (f := f) hf
  have hm : StronglyMeasurable (fun q : ℝ × (ℝ × ℂ) => E q.1 (R₁ (f q.2))) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun r : ℝ => fun p : ℝ × ℂ => E r (R₁ (f p)))
      (fun p => hE (R₁ (f p)))
      (fun r => (E r).continuous.comp_stronglyMeasurable
        (f := fun p : ℝ × ℂ => R₁ (f p)) hRf)
  exact hm.comp_measurable
    (show Measurable (fun p : ℝ × ℂ => (t-p.1,p)) from by fun_prop)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalDefectHeatFubiniPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "X" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fop" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fcol" => chartHeatLocalDefectColumnTotal (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD

local instance receivedLocalDefectHeatFubiniReal : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
attribute [local instance 101] secondCountableTopologyEither_of_left

theorem stronglyMeasurable_complexFibreReceivedLocalDefectHeatColumn (t : ℝ) :
    StronglyMeasurable (fun p : ℝ × ℂ => Heat (t-p.1) (R (Fcol p.1 p.2))) := by
  exact receivedDefect_shift_stronglyMeasurable
    (E := Heat)
    (fun w => complexFibreIntegratedHeatReal_continuous C σ hSmooth L P A H w)
    R (fun p : ℝ × ℂ => Fcol p.1 p.2)
    (stronglyMeasurable_chartHeatLocalDefectColumnTotal (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD) t

theorem exists_complexFibreReceivedLocalDefectHeatFubini {d : ℝ} (hd : 0 < d) :
    ∃ T > 0, T ≤ τ ∧ ∀ S : Set ℂ, IsCompact S →
      (∀ y ∈ S, ∀ z ∈ ball y d, ψ z = 1) → ∀ u : ChartL2,
      (∀ᵐ y ∂volume, y ∉ S → u y = 0) → ∀ t > 0, t ≤ T →
        Integrable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2)))
          (((volume : Measure ℝ).restrict (Ioo 0 t)).prod (volume : Measure ℂ)) ∧
        (∫ s in Ioo 0 t, Heat (t-s) (R (Fop s u))) =
          ∫ y : ℂ, u y • (∫ s in Ioo 0 t, Heat (t-s) (R (Fcol s y))) := by
  obtain ⟨T,hT,hTτ,N,hN,hbound⟩ :=
    exists_chartHeatLocalDefectColumn_halfPower_bound (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hd
  refine ⟨T,hT,hTτ,?_⟩
  intro S hS hflat u hu t ht htT
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm : StronglyMeasurable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2))) :=
    ((Lp.stronglyMeasurable u).comp_measurable measurable_snd).smul
      (stronglyMeasurable_complexFibreReceivedLocalDefectHeatColumn C σ hSmooth L P A H j ψ hψ LD t)
  have hmajorant : Integrable (fun p : ℝ × ℂ =>
      (‖R‖*N*(Real.sqrt p.1)⁻¹) * S.indicator (fun y => ‖u y‖) p.2) (ν.prod volume) :=
    ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (‖R‖*N)).mul_prod
      (integrable_compactIndicator_planeL2_norm S hS u)
  have htime : ∀ᵐ p : ℝ × ℂ ∂ν.prod volume, p.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hsource : ∀ᵐ p : ℝ × ℂ ∂ν.prod volume, p.2 ∉ S → u p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hu
  have hprod : Integrable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2)))
      (ν.prod volume) := by
    apply hmajorant.mono' hm.aestronglyMeasurable
    filter_upwards [htime,hsource] with p hp hu0
    by_cases hy : p.2 ∈ S
    · rw [indicator_of_mem hy,norm_smul]
      have hF := hbound p.2 (hflat p.2 hy) p.1 hp.1 (hp.2.le.trans htT)
      calc
        _ ≤ ‖u p.2‖ * ‖R (Fcol p.1 p.2)‖ :=
          mul_le_mul_of_nonneg_left (complexFibreIntegratedHeatReal_norm_apply_le
            C σ hSmooth L P A H (t-p.1) _) (norm_nonneg _)
        _ ≤ ‖u p.2‖ * (‖R‖*‖Fcol p.1 p.2‖) :=
          mul_le_mul_of_nonneg_left ((R).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖u p.2‖ * (‖R‖*(N/Real.sqrt p.1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (R).opNorm_nonneg) (norm_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    · simp only [indicator_of_notMem hy,hu0 hy,zero_smul,norm_zero,mul_zero,le_refl]
  refine ⟨hprod,?_⟩
  have hinner (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Heat (t-s) (R (Fop s u)) = ∫ y : ℂ, u y • Heat (t-s) (R (Fcol s y)) := by
    have hsτ : s ≤ τ := hs.2.le.trans (htT.trans hTτ)
    let L₀ := (Heat (t-s)).comp R
    change L₀ (Fop s u) = _
    rw [chartHeatLocalVolterraDefectOperator_eq_integral_columns (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ u,
      ← L₀.integral_comp_comm (chartHeatLocalDefectColumn_integrable (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ u)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change L₀ (u y • chartHeatLocalDefectColumn (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD s hs.1 hsτ y) =
          u y • Heat (t-s) (R (Fcol s y))
      rw [map_smul,chartHeatLocalDefectColumnTotal_pos (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ y]
      rfl
  calc
    _ = ∫ s in Ioo 0 t, ∫ y : ℂ, u y • Heat (t-s) (R (Fcol s y)) :=
      setIntegral_congr_fun measurableSet_Ioo hinner
    _ = ∫ y : ℂ, ∫ s in Ioo 0 t, u y • Heat (t-s) (R (Fcol s y)) := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => integral_smul (u y) _


/-! ### Hypothesis-form variants (explicit time windows) -/

theorem receivedLocalDefectHeatFubini_hf {d : ℝ} {T N : ℝ} (hTτ : T ≤ τ) (hN : 0 ≤ N)
    (hbound : (∀ y : ℂ, (∀ z ∈ ball y d, ψ z = 1) → ∀ t > 0, t ≤ T → ‖chartHeatLocalDefectColumnTotal (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD t y‖ ≤ N / Real.sqrt t)) :
    ∀ S : Set ℂ, IsCompact S →
      (∀ y ∈ S, ∀ z ∈ ball y d, ψ z = 1) → ∀ u : ChartL2,
      (∀ᵐ y ∂volume, y ∉ S → u y = 0) → ∀ t > 0, t ≤ T →
        Integrable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2)))
          (((volume : Measure ℝ).restrict (Ioo 0 t)).prod (volume : Measure ℂ)) ∧
        (∫ s in Ioo 0 t, Heat (t-s) (R (Fop s u))) =
          ∫ y : ℂ, u y • (∫ s in Ioo 0 t, Heat (t-s) (R (Fcol s y))) := by
  intro S hS hflat u hu t ht htT
  let ν := (volume : Measure ℝ).restrict (Ioo 0 t)
  have hm : StronglyMeasurable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2))) :=
    ((Lp.stronglyMeasurable u).comp_measurable measurable_snd).smul
      (stronglyMeasurable_complexFibreReceivedLocalDefectHeatColumn C σ hSmooth L P A H j ψ hψ LD t)
  have hmajorant : Integrable (fun p : ℝ × ℂ =>
      (‖R‖*N*(Real.sqrt p.1)⁻¹) * S.indicator (fun y => ‖u y‖) p.2) (ν.prod volume) :=
    ((integrableOn_chartHeatTime_inv_sqrt ht).const_mul (‖R‖*N)).mul_prod
      (integrable_compactIndicator_planeL2_norm S hS u)
  have htime : ∀ᵐ p : ℝ × ℂ ∂ν.prod volume, p.1 ∈ Ioo 0 t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have hsource : ∀ᵐ p : ℝ × ℂ ∂ν.prod volume, p.2 ∉ S → u p.2 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae hu
  have hprod : Integrable (fun p : ℝ × ℂ => u p.2 • Heat (t-p.1) (R (Fcol p.1 p.2)))
      (ν.prod volume) := by
    apply hmajorant.mono' hm.aestronglyMeasurable
    filter_upwards [htime,hsource] with p hp hu0
    by_cases hy : p.2 ∈ S
    · rw [indicator_of_mem hy,norm_smul]
      have hF := hbound p.2 (hflat p.2 hy) p.1 hp.1 (hp.2.le.trans htT)
      calc
        _ ≤ ‖u p.2‖ * ‖R (Fcol p.1 p.2)‖ :=
          mul_le_mul_of_nonneg_left (complexFibreIntegratedHeatReal_norm_apply_le
            C σ hSmooth L P A H (t-p.1) _) (norm_nonneg _)
        _ ≤ ‖u p.2‖ * (‖R‖*‖Fcol p.1 p.2‖) :=
          mul_le_mul_of_nonneg_left ((R).le_opNorm _) (norm_nonneg _)
        _ ≤ ‖u p.2‖ * (‖R‖*(N/Real.sqrt p.1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (R).opNorm_nonneg) (norm_nonneg _)
        _ = _ := by rw [div_eq_mul_inv]; ring
    · simp only [indicator_of_notMem hy,hu0 hy,zero_smul,norm_zero,mul_zero,le_refl]
  refine ⟨hprod,?_⟩
  have hinner (s : ℝ) (hs : s ∈ Ioo 0 t) :
      Heat (t-s) (R (Fop s u)) = ∫ y : ℂ, u y • Heat (t-s) (R (Fcol s y)) := by
    have hsτ : s ≤ τ := hs.2.le.trans (htT.trans hTτ)
    let L₀ := (Heat (t-s)).comp R
    change L₀ (Fop s u) = _
    rw [chartHeatLocalVolterraDefectOperator_eq_integral_columns (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ u,
      ← L₀.integral_comp_comm (chartHeatLocalDefectColumn_integrable (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ u)]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change L₀ (u y • chartHeatLocalDefectColumn (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD s hs.1 hsτ y) =
          u y • Heat (t-s) (R (Fcol s y))
      rw [map_smul,chartHeatLocalDefectColumnTotal_pos (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD hs.1 hsτ y]
      rfl
  calc
    _ = ∫ s in Ioo 0 t, ∫ y : ℂ, u y • Heat (t-s) (R (Fcol s y)) :=
      setIntegral_congr_fun measurableSet_Ioo hinner
    _ = ∫ y : ℂ, ∫ s in Ioo 0 t, u y • Heat (t-s) (R (Fcol s y)) := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => integral_smul (u y) _

end ArithCoh.Archimedean.UHG.L