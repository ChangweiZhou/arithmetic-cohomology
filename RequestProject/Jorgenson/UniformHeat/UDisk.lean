module

public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffLocalDiagonalComparison
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalDefectColumnTime
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibrePartitionHeatTraceLocalization
public import RequestProject.Archimedean.ComplexFibreDiskLocalWeightedTrace
public import RequestProject.Jorgenson.UniformHeat.UDefect
public import RequestProject.Jorgenson.UniformHeat.GlobalEnvelope
public import RequestProject.Jorgenson.ForwardJorgensonSeeleyWeighted

/-!
# Uniform disk-localized weighted trace along the conformal family

`u`-uniform version of `exists_complexFibreDiskGlobalWeightedTrace_of_norm_le_one`: for the
conformal family `A_u = e^{uΦ}A`, the localized weighted diagonal integral of the literal
corrected kernel `Hcorr_u` has the local Seeley model with time window and remainder constant
independent of `u ∈ [0,1]`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG.L

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance uDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance uDiskIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P

/-- Uniform local envelope data on a chart for a fixed cutoff. -/
theorem exists_uniform_localEnvelopeData (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (j : P.frames) (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ Cr ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∃ LD : LocalEnvelopeData
      ((W.conformalArea A u).weight j.val) (H.weight j.val) ((W.conformalArea A u).smooth j.val)
      (H.smooth j.val) ((W.conformalArea A u).positive j.val) (H.positive j.val) ψ hψ,
      LD.Cr = Cr := by
  obtain ⟨B, hB, Cc, hCc, hU⟩ := exists_uniform_LocalResidualComparisonEnvelopes (H.weight j.val)
    (chartConformalFamily P A W j) (H.smooth j.val) (H.positive j.val) ψ hψ
  refine ⟨Cc, hCc, fun u hu => ?_⟩
  obtain ⟨hQ, -, hF, -⟩ := hU u hu
  have hp : heatResidualProfile Cc 0 = fun t => Cc / Real.sqrt t := by
    funext t
    simp only [heatResidualProfile, pow_zero, mul_one]
  exact ⟨⟨hψ, Cc, hCc, by rw [hp]; exact hF, B, hB, hQ⟩, rfl⟩


theorem localResolventTime_eq {Ω : Opens ℂ} {A' H' : ℂ → ℝ}
    {hA : ContDiffOn ℝ ∞ A' Ω} {hH : ContDiffOn ℝ ∞ H' Ω}
    {hApos : ∀ z ∈ Ω, 0 < A' z} {hHpos : ∀ z ∈ Ω, 0 < H' z}
    {ψ : 𝓓(Ω, ℝ)} {hψ : ∀ z, ‖ψ z‖ ≤ 1}
    (LD : LocalEnvelopeData A' H' hA hH hApos hHpos ψ hψ) {Cr : ℝ} (h : LD.Cr = Cr) :
    chartHeatLocalResidualResolventTime A' H' hA hH hApos hHpos ψ hψ LD =
      min 1 (((4*Real.pi*(Cr+1))⁻¹)^2) := by
  rw [chartHeatLocalResidualResolventTime, h]

theorem globalResolventTime_eq (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (ED : FrozenEnvelopeData C σ hSmooth L P A' H) {b : ℝ} (h : ED.b = b) :
    complexFibreFrozenResidualResolventTime C σ hSmooth L P A' H ED =
      min 1 (((4 * Real.pi * b)⁻¹) ^ 2) := by
  rw [complexFibreFrozenResidualResolventTime, h]

theorem massConstant_eq (A' : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (ED : FrozenEnvelopeData C σ hSmooth L P A' H) {B b : ℝ} (hB : ED.B = B) (hb : ED.b = b) :
    complexFibreFrozenCorrectedKernelMassConstant C σ hSmooth L P A' H ED = B + 4*B*b := by
  rw [complexFibreFrozenCorrectedKernelMassConstant, hB, hb]

/-- **Uniform disk-localized weighted trace.** -/
theorem exists_uniform_diskGlobalWeightedTrace (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i))
    (α : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ))
    (hα : ∀ z, ‖α z‖ ≤ 1)
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : ∀ z, η z = (α z : ℂ) * ρ i z)
    (hηsupport : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) :
    ∃ τ > 0, ∃ B ≥ 0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (α x : ℂ) *
        complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
          (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α x : ℂ) *
          complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t
            (i,x) (i,x)) -
        chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val) (H.weight i.val) η t‖ ≤
        B * Real.sqrt t := by
  classical
  let Fm := chartConformalFamily P A W i
  have hgap : r < 2*r := by linarith
  have hinner : ball c r ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val :=
    (ball_subset_ball (by linarith : r ≤ 2*r)).trans (ball_subset_closedBall.trans hchart)
  obtain ⟨ψ₀,hψ₀,hflat,τ₀,hτ₀,hτ₀1,htrace⟩ :=
    exists_uniform_LocalWeightedTraceAsymptotic Fm (H.smooth i.val) (H.positive i.val) hchart hgap
  let ψ := chartHeatRealTestOnLargerOpen (ball_subset_closedBall.trans hchart) ψ₀
  have hψ : ∀ z, ‖ψ z‖ ≤ 1 := hψ₀
  have hψsupport : tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i) :=
    ψ₀.tsupport_subset.trans (ball_subset_closedBall.trans hreceiving)
  obtain ⟨Cl, hCl, hlocal⟩ := htrace η
  obtain ⟨β,hβ,hβnear,hβdisk,hβglobal,d,hd,hβflat⟩ :=
    exists_complexFibrePartitionHeatSourceCutoff C σ hSmooth L P i hinner η hηsupport ψ hflat
  obtain ⟨Be, hBe, b, hb, hED⟩ := exists_conformalEnvelopeData P A H W
  obtain ⟨Cr, hCr, hLD⟩ := exists_uniform_localEnvelopeData P A H W i ψ hψ
  obtain ⟨τd, hτd, hτd1, K₀, hK₀, hdef⟩ := exists_uniform_LocalVolterraMultiplierDefectBound
    (H.weight i.val) Fm (H.smooth i.val) (H.positive i.val) ψ hψ hd
  choose bc hbc hcoeff using fun i' : P.frames =>
    exists_complexFibreContinuousReceivingCoefficient_norm_bound C σ hSmooth L P i' i
      (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P i)
  let Nb := (∑ i', bc i') * K₀
  have hNb : 0 ≤ Nb := mul_nonneg (Finset.sum_nonneg fun i' _ => hbc i') hK₀
  let τl : ℝ := min 1 (((4*Real.pi*(Cr+1))⁻¹)^2)
  let τg : ℝ := min 1 (((4*Real.pi*b)⁻¹)^2)
  have hτl : 0 < τl := lt_min one_pos (by positivity)
  have hτg : 0 < τg := lt_min one_pos (by positivity)
  let τ := min τ₀ (min (min (min τd τl) τd) (min τd τg))
  have hτ : 0 < τ := lt_min hτ₀ (lt_min (lt_min (lt_min hτd hτl) hτd) (lt_min hτd hτg))
  let Mass : ℝ := Be + 4*Be*b
  have hMass : 0 ≤ Mass := by positivity
  let αchart := chartHeatRealTestOnLargerOpen hinner α
  let ηchart : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℂ) := {
    toFun := η
    contDiff' := η.contDiff
    hasCompactSupport' := η.hasCompactSupport
    tsupport_subset' := η.tsupport_subset.trans hinner }
  have hαnorm : ∀ x, ‖αchart x‖ ≤ 1 := fun x => hα x
  have hβη : ∀ x ∈ tsupport (ηchart : ℂ → ℂ), β x = 1 :=
    fun x hx => hβnear.self_of_nhdsSet x hx
  refine ⟨τ, hτ, (2*Mass*Nb) * volume.real (tsupport (α : ℂ → ℝ)) + Cl, by positivity, ?_⟩
  intro u hu t ht htτ
  obtain ⟨ED, hEDB, hEDb⟩ := hED u hu
  obtain ⟨LD, hLDC⟩ := hLD u hu
  have htτ₀ : t ≤ τ₀ := htτ.trans (min_le_left _ _)
  have htw : t ≤ min (min τd τl) τd := htτ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htg' : t ≤ min τd τg := htτ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτlLD := localResolventTime_eq LD hLDC
  have hτgED := globalResolventTime_eq P H _ ED hEDb
  have hMassED := massConstant_eq P H _ ED hEDB hEDb
  have htg : t ≤ complexFibreFrozenResidualResolventTime C σ hSmooth L P (W.conformalArea A u) H ED := by
    rw [hτgED]; exact htg'.trans (min_le_right _ _)
  -- column and kernel bounds at `u`
  obtain ⟨Nc, hNc, hcol⟩ := chartHeatLocalDefectColumn_halfPower_bound_hf
    ((W.conformalArea A u).weight i.val) (H.weight i.val) ((W.conformalArea A u).smooth i.val)
    (H.smooth i.val) ((W.conformalArea A u).positive i.val) (H.positive i.val) ψ hψ LD
    hτd hK₀ (hdef u hu)
  have hker := receivedLocalDefectKernel_halfPower_bound_hf C σ hSmooth L P (W.conformalArea A u) H
    i ψ bc hbc (fun i' f x => hcoeff i' f x) hK₀ (hdef u hu)
  have hTal : min τd (chartHeatLocalResidualResolventTime ((W.conformalArea A u).weight i.val)
      (H.weight i.val) ((W.conformalArea A u).smooth i.val) (H.smooth i.val)
      ((W.conformalArea A u).positive i.val) (H.positive i.val) ψ hψ LD) ≤
      chartHeatLocalResidualResolventTime ((W.conformalArea A u).weight i.val)
      (H.weight i.val) ((W.conformalArea A u).smooth i.val) (H.smooth i.val)
      ((W.conformalArea A u).positive i.val) (H.positive i.val) ψ hψ LD := min_le_right _ _
  have hcmp := cutoffLocalDiagonalComparison_hf C σ hSmooth L P (W.conformalArea A u) H ED i ψ hψ LD
    β hβ αchart hαnorm ηchart hη hψsupport hβglobal hβη hd hβflat hTal hNc hcol hNb hker
  have htc : t ≤ min (min (min τd (chartHeatLocalResidualResolventTime ((W.conformalArea A u).weight i.val)
      (H.weight i.val) ((W.conformalArea A u).smooth i.val) (H.smooth i.val)
      ((W.conformalArea A u).positive i.val) (H.positive i.val) ψ hψ LD)) τd)
      (min τd (complexFibreFrozenResidualResolventTime C σ hSmooth L P (W.conformalArea A u) H ED)) := by
    rw [hτlLD, hτgED]; exact le_min htw htg'
  have hc := hcmp t ht htc
  rw [hMassED] at hc
  -- the local trace
  obtain ⟨hgi₀, hgm₀⟩ := hlocal u hu t ht htτ₀
  have hηouter : Function.support (η : ℂ → ℂ) ⊆ ball c (2*r) := by
    intro x hx
    have hxi := η.tsupport_subset (subset_tsupport _ hx)
    exact lt_trans (show dist x c < r from hxi) hgap
  have hdensity : (fun x : ℂ => η x * ((Fm.A u x * H.weight i.val x : ℝ) : ℂ) *
      chartHeatDiskCorrectedDiagonal (Fm.A u) (H.weight i.val)
        (Fm.smooth u) (H.smooth i.val) (Fm.pos u hu) (H.positive i.val) hchart ψ₀ t x) =
      (fun x : ℂ => η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P (W.conformalArea A u) H
        i ψ t x x) := by
    funext x
    exact chartHeatLocalWeightedTraceDensity_eq_kernel ((W.conformalArea A u).weight i.val) (H.weight i.val)
      ((Fm.smooth u).mono (ball_subset_closedBall.trans hchart))
      ((H.smooth i.val).mono (ball_subset_closedBall.trans hchart))
      (fun z hz => Fm.pos u hu z (hchart (ball_subset_closedBall hz)))
      (fun z hz => H.positive i.val z (hchart (ball_subset_closedBall hz)))
      ψ₀ η hηouter t x
  have hgi : Integrable (fun x : ℂ => η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P
      (W.conformalArea A u) H i ψ t x x) := by
    rw [← hdensity]; exact hgi₀
  have hgm : ‖(∫ x : ℂ, η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P
      (W.conformalArea A u) H i ψ t x x) -
      chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val) (H.weight i.val) η t‖ ≤
      Cl * Real.sqrt t := by
    unfold chartHeatDiskWeightedTrace at hgm₀
    rw [hdensity] at hgm₀
    exact hgm₀
  have hfi : Integrable (fun x : ℂ => (α x : ℂ) *
      complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P (W.conformalArea A u) H t (i,x) (i,x)) := by
    have hf := complexFibreFrozenCorrectedCountedKernel_chart_diagonal_integrable
      C σ hSmooth L P (W.conformalArea A u) H ED i ht htg
    refine hf.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp α.contDiff.continuous).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        simpa only [Complex.norm_real] using hα x
  have hdifference :
      ‖(∫ x : ℂ, (α x : ℂ) * complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P
          (W.conformalArea A u) H t (i,x) (i,x)) -
        (∫ x : ℂ, η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P
          (W.conformalArea A u) H i ψ t x x)‖ ≤
        ((2*Mass*Nb) * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t :=
    norm_integral_sub_le_sqrt_of_finite_support volume hfi hgi α.hasCompactSupport.measure_lt_top
      (fun x hx => sub_eq_zero.mp (hc.2 x hx)) (fun x _ => hc.1 x)
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ‖(∫ x : ℂ, (α x : ℂ) * complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P
          (W.conformalArea A u) H t (i,x) (i,x)) -
          (∫ x : ℂ, η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P
          (W.conformalArea A u) H i ψ t x x)‖ +
        ‖(∫ x : ℂ, η x * complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P
          (W.conformalArea A u) H i ψ t x x) -
          chartHeatIntegratedTraceModel ((W.conformalArea A u).weight i.val) (H.weight i.val) η t‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ((2*Mass*Nb) * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t + Cl * Real.sqrt t :=
      add_le_add hdifference hgm
    _ = _ := by ring

end ArithCoh.Archimedean.UHG.L
