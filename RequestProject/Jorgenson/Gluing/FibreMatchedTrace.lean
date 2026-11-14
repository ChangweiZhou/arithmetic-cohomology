module

public import RequestProject.Jorgenson.Gluing.UniformGapTrace
public import RequestProject.Jorgenson.Gluing.GluingAssemblyResidual

/-!
# The fibre trace bound at the matched radii (residual `FibreUniformTraceMatched`)

`exists_traceGraph_bound` bounds the circle trace on a **fixed** annulus `[a, b]`; its constant
blows up as the annulus shrinks to `0`. At the matched radii the inner cut circle
`|z| = ρ₁ = |τ|/r₀` shrinks to `0`, but its collar has a fixed **logarithmic** width. For the NS
twist `τ_c = ½` the trace `traceCoord = √w · r^{½} · F̂ₙ(r)` is **scale invariant** on a flat
collar (`H = |z|`, `A = |z|⁻²`):

* **`exists_traceGraph_bound_scaled`**: for a model annulus `a < 1 < b` there is `K` such that
  for every line atlas and every NS circle `c` (`c.τ = ½`) whose chart is flat on the scaled
  annulus `[c.r₀ a, c.r₀ b]`, `‖traceGraph c u‖ ≤ √K ‖u‖`. Proof: rescale `G(ζ) = F(r₀ ζ)`, apply
  the model Fourier bound `exists_circleCoeff_bound` at radius `1`, change variables
  (`Measure.integral_comp_smul`) and compare with the flat densities; the factor `r₀^{2τ_c} = r₀`
  cancels the Jacobian `r₀⁻¹`.
* **`fibreForm_trace_matched`**: one `Γ` bounding `‖γ‖` of every fibre form at the matched radii
  `ρ₁ = |τ|/r₀`, `ρ₂ = r₀` (`r₀ ≤ ⅛`), for all `τ`;
* **`fibreUniformTraceMatched_of_le`**: the residual `FibreUniformTraceMatched` for `r₀ ≤ ⅛`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology InnerProductSpace ENNReal Manifold
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.FibreMatched

open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.UniformGap

/-! ### Scaling -/

theorem mem_annulus_smul {l a b : ℝ} (hl : 0 < l) {ζ : ℂ} (h : ζ ∈ annulus a b) :
    l • ζ ∈ annulus (l * a) (l * b) := by
  have e : ‖l • ζ‖ = l * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  exact ⟨by rw [e]; exact mul_le_mul_of_nonneg_left h.1 hl.le,
    by rw [e]; exact mul_le_mul_of_nonneg_left h.2 hl.le⟩

theorem mem_annulus_smul_iff {l a b : ℝ} (hl : 0 < l) (ζ : ℂ) :
    l • ζ ∈ annulus (l * a) (l * b) ↔ ζ ∈ annulus a b := by
  have e : ‖l • ζ‖ = l * ‖ζ‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  simp only [annulus, mem_setOf_eq, e]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_mul_le_mul_left h1 hl, le_of_mul_le_mul_left h2 hl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_le_mul_of_nonneg_left h1 hl.le, mul_le_mul_of_nonneg_left h2 hl.le⟩

theorem circleCoeff_smul {l : ℝ} (hl : 0 < l) (F : ℂ → ℂ) (n : ℤ) :
    circleCoeff 1 (fun ζ => F (l • ζ)) n = circleCoeff l F n := by
  unfold circleCoeff
  congr 1
  funext θ
  simp only [cyl, Real.log_one, Real.exp_zero, Real.exp_log hl, Complex.real_smul,
    Complex.ofReal_one, one_mul]

theorem localDbar_smul {l : ℝ} {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F (l • z)) :
    ArithCoh.Archimedean.localDbar (fun ζ => F (l • ζ)) z =
      (l : ℂ) * ArithCoh.Archimedean.localDbar F (l • z) := by
  have h : HasFDerivAt (fun ζ : ℂ => F (l • ζ))
      ((fderiv ℝ F (l • z)).comp (l • ContinuousLinearMap.id ℝ ℂ)) z :=
    hF.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul l)
  unfold ArithCoh.Archimedean.localDbar
  rw [h.fderiv]
  simp only [ArithCoh.Archimedean.dbarCoefficient_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
    map_smul]
  simp only [Complex.real_smul]
  ring

/-! ### The scale-invariant trace bound -/

set_option maxHeartbeats 4000000 in
/-- **The scale-invariant NS trace bound on a flat collar of fixed logarithmic width.** -/
theorem exists_traceGraph_bound_scaled {a b : ℝ} (ha : 0 < a) (h₁ : a < 1) (h₂ : 1 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
      {𝔛 : LineAtlas 𝔐} (P : ComplexFibreFiniteFramePartition 𝔛)
      (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
      (c : NeckCircle 𝔛), c.τ = 1 / 2 →
      annulus (c.r₀ * a) (c.r₀ * b) ⊆ (complexFibreLineFrameChart 𝔛 c.j).target →
      (∀ z ∈ annulus (c.r₀ * a) (c.r₀ * b), A.weight c.j z = (‖z‖ ^ 2)⁻¹) →
      (∀ z ∈ annulus (c.r₀ * a) (c.r₀ * b), H.weight c.j z = ‖z‖) →
      ∀ u, ‖traceGraph c P A H u‖ ≤ Real.sqrt K * ‖u‖ := by
  obtain ⟨C₁, hC₁, hF⟩ := exists_circleCoeff_bound ha h₁ h₂
  set m := max a⁻¹ b with hmd
  have hm : 0 < m := lt_max_of_lt_right (by linarith)
  refine ⟨2 * C₁ * m, by positivity, ?_⟩
  intro 𝔐 _ _ _ 𝔛 P A H c hcτ hsub hA hH
  set K := 2 * C₁ * m
  have hK : 0 ≤ K := by positivity
  set l := c.r₀ with hld
  have hl : 0 < l := c.r₀_pos
  have hsmooth : ∀ (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (S : Finset ℤ),
      ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2 ≤ K * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
    intro f S
    set F := chartRep 𝔛 f c.j
    set T := (complexFibreLineFrameChart 𝔛 c.j).target
    have hTo : IsOpen T := (complexFibreLineFrameChart 𝔛 c.j).open_target
    have hFc : ContDiffOn ℝ 1 F T := (chartRep_contDiffOn 𝔛 f c.j).of_le (by simp)
    have hFd : ∀ z ∈ T, DifferentiableAt ℝ F z := fun z hz =>
      (hFc.differentiableOn (by norm_num) z hz).differentiableAt (hTo.mem_nhds hz)
    set G : ℂ → ℂ := fun ζ => F (l • ζ) with hGd
    set U : Set ℂ := (fun ζ : ℂ => l • ζ) ⁻¹' T
    have hU : IsOpen U := hTo.preimage (continuous_const_smul l)
    have hGc : ContDiffOn ℝ 1 G U :=
      hFc.comp (contDiff_const_smul l).contDiffOn (fun ζ hζ => hζ)
    have hsubU : annulus a b ⊆ U := fun ζ hζ => hsub (mem_annulus_smul hl hζ)
    have hb := hF U G hU hsubU hGc S
    simp only [hGd, circleCoeff_smul hl] at hb
    -- the rescaled energy density
    set g : ℂ → ℂ → ℝ := fun _ z =>
      l ^ 2 * ‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 + ‖F z‖ ^ 2 with hgd
    have hEG : ∀ ζ ∈ annulus a b, energyDensity G ζ = g 0 (l • ζ) := by
      intro ζ hζ
      have hT : l • ζ ∈ T := hsub (mem_annulus_smul hl hζ)
      simp only [energyDensity, hGd, hgd]
      rw [localDbar_smul (hFd _ hT), norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le,
        mul_pow]
    set D₁ := complexFibreLineDbarEnergyDensity 𝔛 H f c.j
    set D₂ := complexFibreLineScalarEnergyDensity 𝔛 A H f c.j
    set R := annulus (l * a) (l * b)
    have hmeas : MeasurableSet R := (isCompact_annulus _ _).isClosed.measurableSet
    have hmeas' : MeasurableSet (annulus a b) := (isCompact_annulus a b).isClosed.measurableSet
    have hD₁c : ContinuousOn D₁ R :=
      (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f c.j).mono hsub
    have hD₂c : ContinuousOn D₂ R :=
      (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f c.j).mono hsub
    have hdc : ContinuousOn (ArithCoh.Archimedean.localDbar F) T :=
      (ArithCoh.Archimedean.dbarCoefficient.restrictScalars ℝ).continuous.comp_continuousOn
        (hFc.continuousOn_fderiv_of_isOpen hTo le_rfl)
    have hgc : ContinuousOn (g 0) R :=
      ((continuousOn_const.mul (hdc.norm.pow 2)).add (hFc.continuousOn.norm.pow 2)).mono hsub
    have hpt : ∀ z ∈ R, g 0 z ≤ l * m * (D₁ z + D₂ z) := by
      intro z hz
      have hzT := hsub hz
      have hz0 : 0 < ‖z‖ := lt_of_lt_of_le (mul_pos hl ha) hz.1
      have e1 : D₁ z = ‖z‖ * ‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 := by
        simp only [D₁, complexFibreLineDbarEnergyDensity,
          complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f c.j hzT,
          Complex.normSq_eq_norm_sq, hH z hz]
        rfl
      have e2 : D₂ z = ‖z‖⁻¹ * ‖F z‖ ^ 2 := by
        simp only [D₂, complexFibreLineScalarEnergyDensity,
          complexFibreOriginalLineCoefficient_eq_representative 𝔛 f c.j hzT,
          Complex.normSq_eq_norm_sq, hA z hz, hH z hz]
        change (‖z‖ ^ 2)⁻¹ * (‖z‖ * ‖F z‖ ^ 2) = _
        field_simp
      rw [e1, e2]
      simp only [hgd]
      set X := ‖ArithCoh.Archimedean.localDbar F z‖ ^ 2
      set Y := ‖F z‖ ^ 2
      have hX : 0 ≤ X := sq_nonneg _
      have hY : 0 ≤ Y := sq_nonneg _
      have hma : a⁻¹ ≤ m := le_max_left _ _
      have hmb : b ≤ m := le_max_right _ _
      -- `l² X ≤ l m ‖z‖ X` (as `l ≤ ‖z‖ m`) and `Y ≤ l m ‖z‖⁻¹ Y` (as `‖z‖ ≤ l m`)
      have k1 : l ≤ ‖z‖ * m := by
        have : l = l * a * a⁻¹ := by field_simp
        calc l = l * a * a⁻¹ := this
          _ ≤ ‖z‖ * m := mul_le_mul hz.1 hma (inv_pos.2 ha).le hz0.le
      have k2 : ‖z‖ ≤ l * m := hz.2.trans (mul_le_mul_of_nonneg_left hmb hl.le)
      have t1 : l ^ 2 * X ≤ l * m * (‖z‖ * X) := by
        have : l ^ 2 * X = l * (l * X) := by ring
        rw [this, show l * m * (‖z‖ * X) = l * ((‖z‖ * m) * X) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right k1 hX) hl.le
      have t2 : Y ≤ l * m * (‖z‖⁻¹ * Y) := by
        have : l * m * (‖z‖⁻¹ * Y) = (l * m / ‖z‖) * Y := by field_simp
        rw [this]
        have : 1 ≤ l * m / ‖z‖ := by rw [le_div_iff₀ hz0]; linarith
        nlinarith
      nlinarith
    have hI₁ : IntegrableOn D₁ R := hD₁c.integrableOn_compact (isCompact_annulus _ _)
    have hI₂ : IntegrableOn D₂ R := hD₂c.integrableOn_compact (isCompact_annulus _ _)
    have hgI : IntegrableOn (g 0) R := hgc.integrableOn_compact (isCompact_annulus _ _)
    have hint : ∫ z in R, g 0 z ≤ l * m * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
      calc ∫ z in R, g 0 z
          ≤ ∫ z in R, l * m * (D₁ z + D₂ z) :=
            setIntegral_mono_on hgI ((hI₁.add hI₂).const_mul _) hmeas hpt
        _ = l * m * ((∫ z, R.indicator D₁ z) + ∫ z, R.indicator D₂ z) := by
            rw [integral_const_mul, integral_add hI₁ hI₂, integral_indicator hmeas,
              integral_indicator hmeas]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add (integral_region_dbarDensity_le P H f c.j hmeas hsub)
              (integral_region_scalarDensity_le P H A f c.j hmeas hsub)) (by positivity)
    -- change of variables
    have hcv : ∫ ζ in annulus a b, energyDensity G ζ = (l ^ 2)⁻¹ * ∫ z in R, g 0 z := by
      rw [setIntegral_congr_fun hmeas' hEG, ← integral_indicator hmeas',
        ← integral_indicator hmeas]
      have e : (annulus a b).indicator (fun ζ => g 0 (l • ζ)) =
          fun ζ => R.indicator (g 0) (l • ζ) := by
        funext ζ
        by_cases hζ : ζ ∈ annulus a b
        · rw [indicator_of_mem hζ, indicator_of_mem ((mem_annulus_smul_iff hl ζ).2 hζ)]
        · rw [indicator_of_notMem hζ,
            indicator_of_notMem (fun h => hζ ((mem_annulus_smul_iff hl ζ).1 h))]
      rw [e, Measure.integral_comp_smul, Complex.finrank_real_complex, smul_eq_mul]
      congr 1
      rw [abs_of_nonneg (by positivity)]
    have hE : 0 ≤ complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
      have h2 : 0 ≤ ∫ z in R, g 0 z :=
        setIntegral_nonneg hmeas fun z _ => by simp only [hgd]; positivity
      have := h2.trans hint
      exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < l * m)
    have hsq : (l ^ c.τ) ^ 2 = l := by
      rw [hcτ, ← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num
    calc ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2
        = ∑ n ∈ S, l * (traceWeight (n + c.τ) * ‖circleCoeff l F n‖ ^ 2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [traceCoord_eq_chartRep, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, c.factor_sq, hsq]
          ring
      _ ≤ ∑ n ∈ S, l * ((1 + c.τ) * (traceWeight n * ‖circleCoeff l F n‖ ^ 2)) := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ hl.le
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (traceWeight_add_le n c.τ c.τ_nonneg) (sq_nonneg _)
      _ = l * (1 + c.τ) * ∑ n ∈ S, traceWeight n * ‖circleCoeff l F n‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ l * 2 * (C₁ * ((l ^ 2)⁻¹ * (l * m * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
            complexFibreIntegratedScalarEnergy 𝔛 P A H f)))) := by
          have h1 : l * (1 + c.τ) ≤ l * 2 := by
            rw [hcτ]; nlinarith
          have hsum : 0 ≤ ∑ n ∈ S, traceWeight n * ‖circleCoeff l F n‖ ^ 2 :=
            Finset.sum_nonneg fun n _ => mul_nonneg (traceWeight_pos _).le (sq_nonneg _)
          refine mul_le_mul h1 (hb.trans ?_) hsum (by positivity)
          rw [hcv]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint (by positivity)) hC₁
      _ = _ := by simp only [K]; field_simp
  -- density
  intro u
  refine (graphOfSmoothLinear_denseRange P A H).induction_on u
    (isClosed_le (traceGraph c P A H).continuous.norm (continuous_const.mul continuous_norm))
    fun f => ?_
  rw [graphOfSmoothLinear_apply, traceGraph_ofSmooth]
  have hE := norm_sq_graphOfSmooth P A H f
  refine lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (by positivity) fun S => ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [mul_pow, Real.sq_sqrt hK, hE]
  exact hsmooth f S

/-! ### The fibre forms at the matched radii -/

section Matched

open ArithCoh.Archimedean ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 2000000 in
/-- **The trace bound at the matched radii**: one `Γ` for all fibre forms with
`ρ₁ = |τ|/r₀`, `ρ₂ = r₀`, `0 < r₀ ≤ ⅛` (no smallness of `τ` needed beyond `ρ₁ < ρ₂`). -/
theorem fibreForm_trace_matched {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 8) :
    ∃ Γ : ℝ, ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ‖τ.value‖ / r₀)
      (h₁₂ : ‖τ.value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4),
      ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ‖ ≤ Γ := by
  obtain ⟨K, hK, hb⟩ := exists_traceGraph_bound_scaled (a := 1 / 2) (b := 2) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨Real.sqrt (K + K), fun τ h₁ h₁₂ h₂ => ?_⟩
  have hτ0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hρ : 4 * ‖τ.value‖ ≤ ‖τ.value‖ / r₀ * (1 / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]; nlinarith
  have hτr : ‖τ.value‖ < r₀ ^ 2 := by
    rw [div_lt_iff₀ hr₀] at h₁₂; nlinarith
  have hcol₁ : ∀ z ∈ annulus (‖τ.value‖ / r₀ * (1 / 2)) (‖τ.value‖ / r₀ * 2),
      4 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 4 := fun z hz =>
    ⟨hρ.trans hz.1, hz.2.trans (by linarith)⟩
  have hcol₂ : ∀ z ∈ annulus (r₀ * (1 / 2)) (r₀ * 2), 4 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 4 :=
    fun z hz => ⟨le_trans (by nlinarith) hz.1, hz.2.trans (by linarith)⟩
  have e : (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ =
      twoTrace (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts _ _ h₁ h₁₂ h₂) := rfl
  rw [e]
  refine norm_twoTrace_le_of _ _ _ _ hK hK ?_ ?_
  · exact hb _ _ _ (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts _ _ h₁ h₁₂ h₂).c₁ rfl
      (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts (hcol₁ z hz).1 (hcol₁ z hz).2)
      (fun z hz => flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol₁ z hz).1 (hcol₁ z hz).2)
      (fun z hz => flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol₁ z hz).1 (hcol₁ z hz).2)
  · exact hb _ _ _ (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts _ _ h₁ h₁₂ h₂).c₂ rfl
      (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts (hcol₂ z hz).1 (hcol₂ z hz).2)
      (fun z hz => flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol₂ z hz).1 (hcol₂ z hz).2)
      (fun z hz => flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol₂ z hz).1 (hcol₂ z hz).2)

/-- **The residual `FibreUniformTraceMatched`** for `0 < r₀ ≤ ⅛` (for every sequence `τ_m`). -/
theorem fibreUniformTraceMatched_of_le (τ : ℕ → Parameter) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ ≤ 1 / 8) :
    GluingAssembly.FibreUniformTraceMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ := by
  obtain ⟨Γ, H⟩ := fibreForm_trace_matched B S hcharts A P e₁ e₂ he₁ he₂ hr₀ hr₀'
  exact ⟨Γ, Eventually.of_forall fun m h₁ h₁₂ h₂ => H (τ m) h₁ h₁₂ h₂⟩

end Matched

end ArithCoh.Jorgenson.Gluing.FibreMatched
