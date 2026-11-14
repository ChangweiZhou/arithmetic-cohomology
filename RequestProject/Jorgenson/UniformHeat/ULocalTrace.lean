module

public import RequestProject.Jorgenson.UniformHeat.UVolterra
public import RequestProject.Archimedean.ChartHeatLocalWeightedTraceIntegrability
public import RequestProject.Archimedean.ChartHeatLocalWeightedTraceAsymptotic

/-!
Uniform local corrected diagonal and weighted trace asymptotics for plane families.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000


theorem exists_uniform_LocalCorrectedRawBounds {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), τ ≤ 1 ∧ ∀ t > 0, t ≤ τ →
      Measurable (fun z : ℂ × ℂ =>
        measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
          (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t z.1 z.2) ∧
      ∃ M ≥ 0, ∀ x y : ℂ,
        ‖measureHeatCorrectedKernel (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
          (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x y‖ ≤ M := by
  obtain ⟨B, hB, C, hC, hU0⟩ :=
    exists_uniform_LocalResidualComparisonEnvelopes H Fm hH hHpos ψ hψ
  let d : ℝ := 4*Real.pi*(C+1)
  have hd : 0 < d := by dsimp [d]; positivity
  let τ : ℝ := min 1 ((d⁻¹)^2)
  have hτ : 0 < τ := lt_min zero_lt_one (sq_pos_of_pos (inv_pos.mpr hd))
  refine ⟨τ,hτ, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  obtain ⟨hQ, hU, hF, hJ⟩ := hU0 υ hυ
  set A := Fm.A υ with hAdef
  have hE : MeasureHeatKernelEnvelope (volume : Measure ℂ)
      (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ)
      (heatResidualProfile C 0) 1 := by
    have hp : heatResidualProfile C 0 = fun t => C/Real.sqrt t := by
      funext t
      simp only [heatResidualProfile,pow_zero,mul_one]
    rw [hp]
    exact hF
  refine ⟨min_le_left _ _, ?_⟩
  intro t ht htτ
  have ht1 : t ≤ 1 := htτ.trans (min_le_left _ _)
  have hsqrt : Real.sqrt t ≤ d⁻¹ :=
    (Real.sqrt_le_iff).2 ⟨(inv_pos.mpr hd).le,htτ.trans (min_le_right _ _)⟩
  have hhalf : 2*Real.pi*C*Real.sqrt t ≤ 1/2 := by
    calc
      _ ≤ (2*Real.pi*C)*d⁻¹ := mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (2*Real.pi*C)/d := by rw [div_eq_mul_inv]
      _ ≤ 1/2 := by
        apply (div_le_iff₀ hd).2
        dsimp [d]
        nlinarith [Real.pi_pos]
  have hsmall : 2*Real.pi*C*Real.sqrt t < 1 := hhalf.trans_lt (by norm_num)
  have hden : 0 < 1-2*Real.pi*C*Real.sqrt t := sub_pos.mpr hsmall
  have hmQ := hQ.measurable.comp
    (show Measurable (fun z : ℂ × ℂ => (t,z.1,z.2)) from by fun_prop)
  have hmTerm (n : ℕ) : Measurable (fun p : ℂ × ℂ =>
      measureHeatParametrixTerm (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) n t p.1 p.2) :=
    (measurable_measureHeatConvolution (volume : Measure ℂ) hQ
      (envelope_measureHeatLeftSignedResidual (volume : Measure ℂ) hC hE n)).comp
      (show Measurable (fun p : ℂ × ℂ => (t,p.1,p.2)) from by fun_prop)
  have hmT : Measurable (fun p : ℂ × ℂ =>
      measureHeatParametrixTail (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) 0 t p.1 p.2) := by
    apply measurable_of_tendsto_metrizable
      (fun n => Finset.measurable_sum (Finset.range n) (fun k _ => hmTerm k))
    apply tendsto_pi_nhds.mpr
    intro p
    have hs := summable_measureHeatParametrixTerm (volume : Measure ℂ)
      hB hC hQ hE ht ht1 hsmall p.1 p.2
    simpa only [measureHeatParametrixTail,Nat.add_zero] using hs.hasSum.tendsto_sum_nat
  refine ⟨?_,B/t+(4*B*C/Real.sqrt t)*(1-2*Real.pi*C*Real.sqrt t)⁻¹,by positivity,?_⟩
  · simpa only [measureHeatCorrectedKernel,measureHeatParametrixTail,Nat.add_zero] using hmQ.sub hmT
  · intro x y
    have hb := norm_measureHeatParametrixTail_le (volume : Measure ℂ)
      hB hC hQ hE 0 ht ht1 hsmall x y
    have hnorm := (norm_sub_le
      (chartHeatLocalizedFirstKernel A ψ t x y)
      (measureHeatParametrixTail (volume : Measure ℂ) (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) 0 t x y)).trans
      (add_le_add (hQ.sup_bound t ht ht1 x y) hb)
    simpa only [measureHeatCorrectedKernel,measureHeatParametrixTail,Nat.add_zero,pow_zero,mul_one] using hnorm



theorem exists_uniform_LocalWeightedTraceIntegrability {Ω : Opens ℂ}
    (H : ℂ → ℝ) (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z)
    (ψ : 𝓓(Ω, ℝ)) (hψ : ∀ z, ‖ψ z‖ ≤ 1) :
    ∃ τ > 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), τ ≤ 1 ∧ ∀ ρ : ℂ → ℂ,
      Continuous ρ → HasCompactSupport ρ → Function.support ρ ⊆ Ω →
      ∀ t > 0, t ≤ τ →
        Measurable (chartHeatLocalWeightedTraceDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ρ t) ∧
        Integrable (chartHeatLocalWeightedTraceDensity (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ ρ t)
          (volume : Measure ℂ) := by
  obtain ⟨τ, hτ, hU0⟩ := exists_uniform_LocalCorrectedRawBounds H Fm hH hHpos ψ hψ
  refine ⟨τ,hτ, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  obtain ⟨hτ1, hraw⟩ := hU0 υ hυ
  set A := Fm.A υ with hAdef
  refine ⟨hτ1, ?_⟩
  intro ρ hρ hρcompact hρΩ t ht htτ
  obtain ⟨hm,M,hM,hbound⟩ := hraw t ht htτ
  have hdiag := hm.comp (show Measurable (fun x : ℂ => (x,x)) from by fun_prop)
  have he : chartHeatLocalWeightedTraceDensity A H hA hH hApos hHpos ψ ρ t =
      fun x => ρ x * measureHeatCorrectedKernel (volume : Measure ℂ)
        (chartHeatLocalizedFirstKernel A ψ)
        (chartHeatLocalizedFullResidual A H hA hH hApos hHpos ψ) t x x := by
    funext x
    exact chartHeatLocalWeightedTraceDensity_eq_kernel A H hA hH hApos hHpos ψ ρ hρΩ t x
  rw [he]
  refine ⟨hρ.measurable.mul hdiag,?_⟩
  exact (hρ.integrable_of_hasCompactSupport hρcompact).mul_bdd hdiag.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hbound x x)


theorem exists_uniform_NestedDiskCutoffCommutatorComparison
    (H : ℂ → ℝ) (z₀ : ℂ) {r R : ℝ}
    (Fm : UniformHeat.PlaneFamily (⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ))
    (hH : ContDiffOn ℝ ∞ H (ball z₀ R)) (hHpos : ∀ z ∈ ball z₀ R, 0 < H z)
    (hgap : r < R) :
    ∃ d > 0, ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧
      (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      (∀ z : ℂ, ψ z ≠ 0 → z ∈ closedBall z₀ R) ∧
      (∀ x ∈ closedBall z₀ r, ∀ z : ℂ, ψ z ≠ 1 → d ≤ ‖z-x‖) ∧
      ∃ C ≥ 0, ∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ r, ∀ t > 0, t ≤ 1 →
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ) t x x‖ +
        ‖measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)
              (chartHeatLocalizedFullResidual (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos ψ)) t x x -
          measureHeatConvolution (volume : Measure ℂ) (chartHeatLocalizedFirstKernel (Fm.A υ) ψ)
            (measureHeatConvolution (volume : Measure ℂ)
              (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)
              (chartHeatLocalizedUnitResidual (Fm.A υ) H ψ)) t x x‖ ≤
          C*Real.sqrt t := by
  obtain ⟨d,hd,ψ,hψ,hψsupport,hsep⟩ := exists_chartHeatNestedDiskCutoff z₀ hgap
  have hflat (x : ℂ) (hx : x ∈ closedBall z₀ r) : ∀ z ∈ ball x d, ψ z = 1 :=
    chartHeatCutoff_eq_one_on_ball_of_separation ψ (hsep x hx)
  have hψone (x : ℂ) (hx : x ∈ closedBall z₀ r) : ψ x = 1 :=
    hflat x hx x (mem_ball_self hd)
  obtain ⟨C₁,hC₁,hfirst⟩ :=
    exists_uniform_FirstCutoffCommutatorComparisonBound H Fm hH hHpos ψ hψ hd
  obtain ⟨C₂,hC₂,hsecond⟩ :=
    exists_uniform_SecondCutoffCommutatorComparisonBound H Fm hH hHpos ψ hψ hd
  refine ⟨d,hd,ψ,hψ,hψone,hψsupport,hsep,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro υ hυ x hx t ht ht1
  calc
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hfirst υ hυ x (hflat x hx) t ht ht1) (hsecond υ hυ x (hflat x hx) t ht ht1)
    _ = _ := by ring

theorem exists_uniform_LocalCorrectedDiagonalAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ τ > 0, τ ≤ 1 ∧ ∃ C ≥ 0, ∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1),
        ∀ x ∈ closedBall z₀ r, ∀ t > 0, t ≤ τ →
          ‖chartHeatDiskCorrectedDiagonal (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos hKΩ ψ t x -
            (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
              (chartHeatMetricJetLaplacian (fun y => Real.log (Fm.A υ y)) x : ℂ) /
                ((24*Real.pi*Fm.A υ x*H x : ℝ) : ℂ) -
              (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
                ((8*Real.pi*Fm.A υ x*H x : ℝ) : ℂ))‖ ≤ C*Real.sqrt t := by
  have hball : ((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ) : Set ℂ) ⊆ Ω :=
    ball_subset_closedBall.trans hKΩ
  let Fr := Fm.restrict hball
  have hHr : ContDiffOn ℝ ∞ H (ball z₀ R) :=
    hH.mono (ball_subset_closedBall.trans hKΩ)
  have hHposr : ∀ z ∈ ball z₀ R, 0 < H z :=
    fun z hz => hHpos z (hKΩ (ball_subset_closedBall hz))
  obtain ⟨d,hd,ψ,hψ,hψone,hsupport,hsep,B,hB,-⟩ :=
    exists_uniform_NestedDiskCutoffCommutatorComparison H z₀ Fr hHr hHposr hgap
  have hinner : closedBall z₀ r ⊆ ball z₀ R := by
    intro x hx
    exact lt_of_le_of_lt (show dist x z₀ ≤ r from hx) hgap
  have hflat : ∀ x ∈ closedBall z₀ r, ∀ z ∈ ball x d, ψ z = 1 :=
    fun x hx => chartHeatCutoff_eq_one_on_ball_of_separation ψ (hsep x hx)
  obtain ⟨τ,hτ,hτ1,C₁,hC₁,hcorrected⟩ :=
    exists_uniform_LocalCorrectedUnitComparison H Fr hHr hHposr ψ hψ
      (isCompact_closedBall z₀ r) hinner hd hflat
  obtain ⟨C₂,hC₂,hunit⟩ := exists_uniform_SelectedCutoffUnitAsymptotic
    Fm hH hHpos hKΩ hgap.le hd ψ ψ.contDiff.continuous.measurable hψ hsupport hsep
  refine ⟨ψ,hψ,hψone,τ,hτ,hτ1,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  intro υ hυ x hx t ht htτ
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hcorrected := hcorrected υ hυ
  have hunit := hunit υ hυ
  set A := Fm.A υ with hAdef
  have ht1 : t ≤ 1 := htτ.trans hτ1
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsqrt1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.2 ht1
  have hxR : x ∈ closedBall z₀ R := le_trans hx hgap.le
  have hb := hunit x hx (Real.sqrt t) hsqrt hsqrt1
  rw [Real.sq_sqrt ht.le,
    chartHeatDiagonalCorrectionConstant_eq_logarithmic_traces
      hA hH hApos hHpos hKΩ hxR] at hb
  have hb' : ‖chartHeatRetainedUnitDiagonal A H ψ t x -
      (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
        (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
          ((24*Real.pi*A x*H x : ℝ) : ℂ) -
        (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
          ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ ≤ C₂*Real.sqrt t := by
    simpa only [sub_eq_add_neg,neg_div,add_assoc] using hb
  calc
    _ ≤ ‖chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x -
          chartHeatRetainedUnitDiagonal A H ψ t x‖ +
        ‖chartHeatRetainedUnitDiagonal A H ψ t x -
          (((Real.pi*t*H x : ℝ) : ℂ)⁻¹ -
            (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ) /
              ((24*Real.pi*A x*H x : ℝ) : ℂ) -
            (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ) /
              ((8*Real.pi*A x*H x : ℝ) : ℂ))‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁*Real.sqrt t+C₂*Real.sqrt t :=
      add_le_add (hcorrected x hx t ht htτ) hb'
    _ = _ := by ring


theorem exists_uniform_LocalWeightedTraceAsymptotic
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω)
    (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {r R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) (hgap : r < R) :
    ∃ ψ : 𝓓((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ),ℝ),
      (∀ z : ℂ, ‖ψ z‖ ≤ 1) ∧ (∀ x ∈ closedBall z₀ r, ψ x = 1) ∧
      ∃ τ > 0, τ ≤ 1 ∧
        ∀ ρ : 𝓓((⟨ball z₀ r,isOpen_ball⟩ : Opens ℂ),ℂ), ∃ C ≥ 0,
          ∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ t > 0, t ≤ τ →
            Integrable (fun x : ℂ => ρ x*((Fm.A υ x*H x : ℝ) : ℂ)*
              chartHeatDiskCorrectedDiagonal (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos
                hKΩ ψ t x) (volume : Measure ℂ) ∧
            ‖chartHeatDiskWeightedTrace (Fm.A υ) H (Fm.smooth υ) hH (Fm.pos υ hυ) hHpos hKΩ ψ ρ t -
              ((∫ x : ℂ, ρ x*(Fm.A υ x : ℂ))/((Real.pi*t : ℝ) : ℂ) -
                (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (Fm.A υ y)) x : ℂ))/
                  ((24*Real.pi : ℝ) : ℂ) -
                (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))/
                  ((8*Real.pi : ℝ) : ℂ))‖ ≤ C*Real.sqrt t := by
  obtain ⟨ψ,hψ,hψone,τ₁,hτ₁,hτ₁1,B,hB,hpointwise⟩ :=
    exists_uniform_LocalCorrectedDiagonalAsymptotic Fm hH hHpos hKΩ hgap
  have hball : ((⟨ball z₀ R,isOpen_ball⟩ : Opens ℂ) : Set ℂ) ⊆ Ω :=
    ball_subset_closedBall.trans hKΩ
  let Fr := Fm.restrict hball
  have hHr : ContDiffOn ℝ ∞ H (ball z₀ R) := hH.mono (ball_subset_closedBall.trans hKΩ)
  have hHposr : ∀ z ∈ ball z₀ R, 0 < H z :=
    fun z hz => hHpos z (hKΩ (ball_subset_closedBall hz))
  obtain ⟨τ₂,hτ₂,hU⟩ := exists_uniform_LocalWeightedTraceIntegrability H Fr hHr hHposr ψ hψ
  obtain ⟨a,ha,b,hab,hrange⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  refine ⟨ψ,hψ,hψone,min τ₁ τ₂,lt_min hτ₁ hτ₂,(min_le_left _ _).trans hτ₁1,?_⟩
  intro ρ
  have hρR : Function.support (ρ : ℂ → ℂ) ⊆ ball z₀ R := by
    intro x hx
    have hxinner := ρ.tsupport_subset (subset_closure hx)
    exact lt_trans (show dist x z₀ < r from hxinner) hgap
  have hρΩ : tsupport (ρ : ℂ → ℂ) ⊆ Ω := by
    intro x hx
    have hxinner : x ∈ closedBall z₀ r := ball_subset_closedBall (ρ.tsupport_subset hx)
    exact hKΩ (le_trans hxinner hgap.le)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨-,-,-,hiW₀⟩ := integrable_chartHeatWeightedTraceCoefficients
    (Fm.smooth 0) hH (Fm.pos 0 h0) hHpos ρ.contDiff.continuous ρ.hasCompactSupport hρΩ
  let L := ∫ x : ℂ, ‖ρ x*((Fm.A 0 x*H x : ℝ) : ℂ)‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  have hb0 : 0 < b := ha.trans_le hab
  refine ⟨B*(b/a)*L,by positivity,?_⟩
  intro υ hυ t ht htτ
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  obtain ⟨-,htrace⟩ := hU υ hυ
  have hpointwise := hpointwise υ hυ
  have hratio : ∀ x, ‖ρ x*((Fm.A υ x*H x : ℝ) : ℂ)‖ ≤ (b/a)*‖ρ x*((Fm.A 0 x*H x : ℝ) : ℂ)‖ := by
    intro x
    by_cases hzero : ρ x = 0
    · simp [hzero]
    · have hx : x ∈ closedBall z₀ R :=
        le_trans (ball_subset_closedBall (ρ.tsupport_subset (subset_closure hzero))) hgap.le
      have hHx := hHpos x (hKΩ hx)
      obtain ⟨hlu, hhu⟩ := hrange υ hυ x hx
      obtain ⟨hl0, hh0⟩ := hrange 0 h0 x hx
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos (ha.trans_le hlu) hHx).le,
        Real.norm_of_nonneg (mul_pos (ha.trans_le hl0) hHx).le]
      have hq : Fm.A υ x ≤ (b/a) * Fm.A 0 x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        nlinarith [mul_le_mul hhu hl0 ha.le hb0.le]
      calc ‖ρ x‖ * (Fm.A υ x * H x) ≤ ‖ρ x‖ * ((b/a) * Fm.A 0 x * H x) := by
            gcongr
        _ = _ := by ring
  set A := Fm.A υ with hAdef
  obtain ⟨hiA,hiLA,hiLH,hiW⟩ := integrable_chartHeatWeightedTraceCoefficients
    hA hH hApos hHpos ρ.contDiff.continuous ρ.hasCompactSupport hρΩ
  let D : ℂ → ℂ := fun x => ρ x*((A x*H x : ℝ) : ℂ)*
    chartHeatDiskCorrectedDiagonal A H hA hH hApos hHpos hKΩ ψ t x
  obtain ⟨hmD,hiD⟩ := htrace ρ ρ.contDiff.continuous ρ.hasCompactSupport hρR t ht
    (htτ.trans (min_le_right _ _))
  have hiD' : Integrable D (volume : Measure ℂ) := hiD
  have hi1 := hiA.div_const ((Real.pi*t : ℝ) : ℂ)
  have hi2 := hiLA.div_const ((24*Real.pi : ℝ) : ℂ)
  have hi3 := hiLH.div_const ((8*Real.pi : ℝ) : ℂ)
  have himodel : Integrable (chartHeatWeightedTraceModel A H ρ t) (volume : Measure ℂ) :=
    (hi1.sub hi2).sub hi3
  have hmodelint : (∫ x : ℂ, chartHeatWeightedTraceModel A H ρ t x) =
      (∫ x : ℂ, ρ x*(A x : ℂ))/((Real.pi*t : ℝ) : ℂ) -
        (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ))/
          ((24*Real.pi : ℝ) : ℂ) -
        (∫ x : ℂ, ρ x*(chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ))/
          ((8*Real.pi : ℝ) : ℂ) := by
    unfold chartHeatWeightedTraceModel
    have h12 := integral_sub hi1 hi2
    have h123 := integral_sub (hi1.sub hi2) hi3
    simp only [Pi.sub_apply] at h12 h123
    rw [h12] at h123
    simpa only [integral_div] using h123
  have hb : ∀ x : ℂ, ‖D x-chartHeatWeightedTraceModel A H ρ t x‖ ≤
      (B*Real.sqrt t)*((b/a)*‖ρ x*((Fm.A 0 x*H x : ℝ) : ℂ)‖) := by
    intro x
    by_cases hzero : ρ x = 0
    · simp only [D,chartHeatWeightedTraceModel,hzero,zero_mul,zero_div,
        sub_self,norm_zero,mul_zero,le_refl]
    · have hx : x ∈ closedBall z₀ r :=
        ball_subset_closedBall (ρ.tsupport_subset (subset_closure hzero))
      have hxΩ := hKΩ (le_trans hx hgap.le)
      have hpoint := hpointwise x hx t ht (htτ.trans (min_le_left _ _))
      dsimp only [D]
      rw [chartHeatWeightedTraceModel_factor A H ρ x
        (hApos x hxΩ).ne' (hHpos x hxΩ).ne' ht.ne',← mul_sub,norm_mul]
      calc
        _ ≤ ‖ρ x*((A x*H x : ℝ) : ℂ)‖*(B*Real.sqrt t) :=
          mul_le_mul_of_nonneg_left hpoint (norm_nonneg _)
        _ ≤ ((b/a)*‖ρ x*((Fm.A 0 x*H x : ℝ) : ℂ)‖)*(B*Real.sqrt t) :=
          mul_le_mul_of_nonneg_right (hratio x) (by positivity)
        _ = _ := mul_comm _ _
  have himajorant := (hiW₀.norm.const_mul (b/a)).const_mul (B*Real.sqrt t)
  refine ⟨hiD',?_⟩
  change ‖(∫ x : ℂ, D x)-_‖ ≤ _
  rw [← hmodelint,← integral_sub hiD' himodel]
  calc
    _ ≤ ∫ x : ℂ, ‖D x-chartHeatWeightedTraceModel A H ρ t x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℂ, (B*Real.sqrt t)*((b/a)*‖ρ x*((Fm.A 0 x*H x : ℝ) : ℂ)‖) :=
      integral_mono_ae (hiD'.sub himodel).norm himajorant (Filter.Eventually.of_forall hb)
    _ = (B*Real.sqrt t)*((b/a)*L) := by rw [integral_const_mul, integral_const_mul]
    _ = _ := by ring

end ArithCoh.Archimedean
