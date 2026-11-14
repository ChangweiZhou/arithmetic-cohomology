module

public import RequestProject.Jorgenson.Gluing.ConvergenceGate
public import RequestProject.Jorgenson.Gluing.CollarDtNRestrictionRegion

/-!
# Uniform closedness and trace constants (T6, (ii) and (iii))

**(ii) Closedness.** Every AtlasPort closed form (`atlasClosedForm`, in particular `fibreForm …`
and `cappedForm …`) satisfies `1 · ‖u‖² ≤ q(u,u) + ‖ι u‖²` exactly: the form domain is the
completed differential graph with `‖u‖² = ‖Ju‖² + ‖Du‖²` (`fibreForm_closed`, `cappedForm_closed`).
So `c₀ = 1` for all `m`.

**(iii) Trace.** The chosen constant `traceConst` of `NeckTraceMap` is opaque and is built from the
collar annulus `[c.r₁, c.r₂]` of the circle, which for the fibre cut is `[4|τ|, …]` (`τ`-dependent).
We re-derive the trace inequality on a **fixed** annulus `[a, b] ∋ r₀` with an explicit
constant depending only on `(a, r₀, b, κ)`:

* **`exists_traceGraph_bound`**: there is `K = K(a, r₀, b, κ)` such that for **every** line atlas,
  partition, area density `A` and metric `H`, and **every** circle `c` with `c.r₀ = r₀`,
  `annulus a b ⊆ target c.j` and `κ ≤ H`, `κ ≤ A H` on the annulus,
  `‖traceGraph c u‖ ≤ √K ‖u‖` on the whole completed graph. (Fourier bound on the fixed annulus,
  `exists_circleCoeff_bound`; pointwise weight bound; **region energy ≤ total energy**,
  `integral_region_dbarDensity_le` — partition-free; density of smooth sections.)
* **`fibreForm_trace_uniform`**: `∃ Γ, ∀ τ` with `8|τ| ≤ ρ₁`: `‖(fibreForm … τ …).γ‖ ≤ Γ`
  (annuli `[ρ₁/2, (ρ₁+ρ₂)/2]`, `[(ρ₁+ρ₂)/2, (ρ₂+¼)/2]` inside the flat collar, `H = |z|`,
  `A = |z|⁻²`).
* **`cappedForm_trace_uniform`**: `∃ Γ, ∀ L` with `2√2 δ_L ≤ r₀`: `‖(cappedForm … L …).γ‖ ≤ Γ`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology InnerProductSpace ENNReal Manifold
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.UniformGap

open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Krein

/-! ### (ii): closedness constant `1` -/

section Closed

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  {Bd : Type*} [NormedAddCommGroup Bd] [InnerProductSpace ℝ Bd] [CompleteSpace Bd]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] Bd) (hγ : Function.Surjective γ)

/-- **(ii)** Every AtlasPort closed form has closedness constant `1`. -/
theorem atlasClosedForm_closed (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    1 * ‖u‖ ^ 2 ≤ (atlasClosedForm 𝔛 P A H γ hγ).q u u +
      ‖(atlasClosedForm 𝔛 P A H γ hγ).ι u‖ ^ 2 :=
  (atlasGraphData 𝔛 P A H).q_closed u

end Closed

/-! ### (iii): a trace bound on a fixed annulus -/

theorem rpow_le_max_one {r τ : ℝ} (hr : 0 < r) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    r ^ τ ≤ max 1 r := by
  rcases le_total r 1 with h | h
  · exact (Real.rpow_le_one hr.le h h0).trans (le_max_left _ _)
  · calc r ^ τ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
      _ = r := Real.rpow_one r
      _ ≤ max 1 r := le_max_right _ _

/-- **The trace inequality on a fixed annulus, with a constant independent of the surface.** -/
theorem exists_traceGraph_bound {a r₀ b κ : ℝ} (ha : 0 < a) (h₁ : a < r₀) (h₂ : r₀ < b)
    (hκ : 0 < κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
      {𝔛 : LineAtlas 𝔐} (P : ComplexFibreFiniteFramePartition 𝔛)
      (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
      (c : NeckCircle 𝔛), c.r₀ = r₀ →
      annulus a b ⊆ (complexFibreLineFrameChart 𝔛 c.j).target →
      (∀ z ∈ annulus a b, κ ≤ H.weight c.j z) →
      (∀ z ∈ annulus a b, κ ≤ A.weight c.j z * H.weight c.j z) →
      ∀ u, ‖traceGraph c P A H u‖ ≤ Real.sqrt K * ‖u‖ := by
  obtain ⟨C₁, hC₁, hF⟩ := exists_circleCoeff_bound ha h₁ h₂
  refine ⟨max 1 r₀ ^ 2 * 2 * C₁ * κ⁻¹, by positivity, ?_⟩
  intro 𝔐 _ _ _ 𝔛 P A H c hc hsub hH hAH
  set K := max 1 r₀ ^ 2 * 2 * C₁ * κ⁻¹
  have hK : 0 ≤ K := by positivity
  have hRm : (c.r₀ ^ c.τ) ^ 2 * (1 + c.τ) ≤ max 1 r₀ ^ 2 * 2 := by
    have h1 : c.r₀ ^ c.τ ≤ max 1 r₀ := by
      rw [← hc]; exact rpow_le_max_one c.r₀_pos c.τ_nonneg c.τ_le
    have h2 : (c.r₀ ^ c.τ) ^ 2 ≤ max 1 r₀ ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg c.r₀_pos.le _) h1 2
    have := c.τ_le
    have := c.τ_nonneg
    nlinarith [sq_nonneg (c.r₀ ^ c.τ), sq_nonneg (max 1 r₀)]
  -- the smooth estimate
  have hsmooth : ∀ (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (S : Finset ℤ),
      ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2 ≤ K * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
    intro f S
    set F := chartRep 𝔛 f c.j
    set T := (complexFibreLineFrameChart 𝔛 c.j).target
    have hFc : ContDiffOn ℝ 1 F T := (chartRep_contDiffOn 𝔛 f c.j).of_le (by simp)
    have hb := hF T F (complexFibreLineFrameChart 𝔛 c.j).open_target hsub hFc S
    rw [← hc] at hb
    -- the annulus energy of `F` is controlled by the region energies
    set D₁ := complexFibreLineDbarEnergyDensity 𝔛 H f c.j
    set D₂ := complexFibreLineScalarEnergyDensity 𝔛 A H f c.j
    have hmeas : MeasurableSet (annulus a b) := (isCompact_annulus a b).isClosed.measurableSet
    have hD₁c : ContinuousOn D₁ (annulus a b) :=
      (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f c.j).mono hsub
    have hD₂c : ContinuousOn D₂ (annulus a b) :=
      (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f c.j).mono hsub
    have hEc : ContinuousOn (energyDensity F) (annulus a b) :=
      (continuousOn_energyDensity (complexFibreLineFrameChart 𝔛 c.j).open_target hFc).mono hsub
    have hpt : ∀ z ∈ annulus a b, energyDensity F z ≤ κ⁻¹ * (D₁ z + D₂ z) := by
      intro z hz
      have hzT := hsub hz
      rw [le_inv_mul_iff₀ hκ]
      simp only [D₁, D₂, energyDensity, complexFibreLineDbarEnergyDensity,
        complexFibreLineScalarEnergyDensity,
        complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f c.j hzT,
        complexFibreOriginalLineCoefficient_eq_representative 𝔛 f c.j hzT,
        Complex.normSq_eq_norm_sq]
      change κ * (‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 + ‖F z‖ ^ 2) ≤
        H.weight c.j z * ‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 +
          A.weight c.j z * (H.weight c.j z * ‖F z‖ ^ 2)
      have e1 := hH z hz
      have e2 := hAH z hz
      nlinarith [sq_nonneg ‖ArithCoh.Archimedean.localDbar F z‖, sq_nonneg ‖F z‖]
    have hI₁ : IntegrableOn D₁ (annulus a b) := hD₁c.integrableOn_compact (isCompact_annulus a b)
    have hI₂ : IntegrableOn D₂ (annulus a b) := hD₂c.integrableOn_compact (isCompact_annulus a b)
    have hint : ∫ z in annulus a b, energyDensity F z ≤
        κ⁻¹ * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
          complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
      calc ∫ z in annulus a b, energyDensity F z
          ≤ ∫ z in annulus a b, κ⁻¹ * (D₁ z + D₂ z) :=
            setIntegral_mono_on (hEc.integrableOn_compact (isCompact_annulus a b))
              ((hI₁.add hI₂).const_mul _) hmeas hpt
        _ = κ⁻¹ * ((∫ z, (annulus a b).indicator D₁ z) + ∫ z, (annulus a b).indicator D₂ z) := by
            rw [integral_const_mul, integral_add hI₁ hI₂, integral_indicator hmeas,
              integral_indicator hmeas]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (add_le_add (integral_region_dbarDensity_le P H f c.j hmeas hsub)
              (integral_region_scalarDensity_le P H A f c.j hmeas hsub))
            (inv_pos.2 hκ).le
    set R := (c.r₀ ^ c.τ) ^ 2
    have hR : 0 ≤ R := by positivity
    have hE : 0 ≤ complexFibreIntegratedDbarEnergy 𝔛 P H f +
        complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
      have h2 : 0 ≤ ∫ z in annulus a b, energyDensity F z :=
        setIntegral_nonneg hmeas fun z _ => by unfold energyDensity; positivity
      by_contra hneg; push_neg at hneg
      have : κ⁻¹ * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
          complexFibreIntegratedScalarEnergy 𝔛 P A H f) < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.2 hκ) hneg
      linarith
    calc ∑ n ∈ S, ‖traceCoord c f n‖ ^ 2
        = ∑ n ∈ S, R * (traceWeight (n + c.τ) * ‖circleCoeff c.r₀ F n‖ ^ 2) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [traceCoord_eq_chartRep, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            sq_abs, c.factor_sq]
          ring
      _ ≤ ∑ n ∈ S, R * ((1 + c.τ) * (traceWeight n * ‖circleCoeff c.r₀ F n‖ ^ 2)) := by
          refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ hR
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (traceWeight_add_le n c.τ c.τ_nonneg) (sq_nonneg _)
      _ = R * (1 + c.τ) * ∑ n ∈ S, traceWeight n * ‖circleCoeff c.r₀ F n‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ R * (1 + c.τ) * (C₁ * (κ⁻¹ * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
            complexFibreIntegratedScalarEnergy 𝔛 P A H f))) := by
          have := c.τ_nonneg
          refine mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hint hC₁)) ?_
          positivity
      _ ≤ max 1 r₀ ^ 2 * 2 * (C₁ * (κ⁻¹ * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
            complexFibreIntegratedScalarEnergy 𝔛 P A H f))) :=
          mul_le_mul_of_nonneg_right hRm (by positivity)
      _ = _ := by simp only [K]; ring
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

/-- The realified circle trace has the same bound. -/
theorem norm_neckTraceReal_le_of {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (c : NeckCircle 𝔛) {K : ℝ} (hK : 0 ≤ K) (h : ∀ u, ‖traceGraph c P A H u‖ ≤ Real.sqrt K * ‖u‖)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    ‖neckTraceReal c P A H u‖ ^ 2 ≤ K * ‖u‖ ^ 2 := by
  rw [neckTraceReal, Realify.map_apply]
  calc ‖Realify.up (traceGraph c P A H (Realify.down u))‖ ^ 2
      ≤ (Real.sqrt K * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h _) 2
    _ = K * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hK]

/-- `‖γ‖ ≤ √(K₁ + K₂)` for a two-component trace `γ = (γ₁, γ₂)` with `‖γᵢ u‖² ≤ Kᵢ ‖u‖²`. -/
theorem opNorm_two_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (γ : V →L[ℝ] TwoCircleTraceSpace) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h₁ : ∀ u, ‖(γ u).fst‖ ^ 2 ≤ K₁ * ‖u‖ ^ 2) (h₂ : ∀ u, ‖(γ u).snd‖ ^ 2 ≤ K₂ * ‖u‖ ^ 2) :
    ‖γ‖ ≤ Real.sqrt (K₁ + K₂) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
  have e := WithLp.prod_norm_sq_eq_of_L2 (γ u)
  have h : ‖γ u‖ ^ 2 ≤ (Real.sqrt (K₁ + K₂) * ‖u‖) ^ 2 := by
    rw [e, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [h₁ u, h₂ u]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

/-! ### The concrete families -/

section Families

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

/-- Flat weights `H = |z|`, `A = |z|⁻²` dominate `κ` on `[a, b]` if `κ ≤ a` and `b ≤ ¼`, `κ ≤ 4`. -/
theorem flat_weight_bounds {κ a b : ℝ} (hκa : κ ≤ a) (ha : 0 < a) (hb : b ≤ 1 / 4) (hκ4 : κ ≤ 4)
    {z : ℂ} (hz : z ∈ annulus a b) {Aw Hw : ℝ} (hA : Aw = (‖z‖ ^ 2)⁻¹) (hH : Hw = ‖z‖) :
    κ ≤ Hw ∧ κ ≤ Aw * Hw := by
  have hz0 : 0 < ‖z‖ := ha.trans_le hz.1
  refine ⟨by rw [hH]; linarith [hz.1], ?_⟩
  rw [hA, hH, show (‖z‖ ^ 2)⁻¹ * ‖z‖ = ‖z‖⁻¹ by field_simp]
  have : 4 ≤ ‖z‖⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hz0]; linarith [hz.2]
  linarith

/-- Generic: the same-chart two-circle trace is bounded by `√(K₁ + K₂)`. -/
theorem norm_twoTrace_le_of {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (Pt : ComplexFibreFiniteFramePartition 𝔛)
    (Ar : ComplexFibreSmoothAreaDensity 𝔛) (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (T : TwoCircleCut 𝔛) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (k₁ : ∀ u, ‖traceGraph T.c₁ Pt Ar Hm u‖ ≤ Real.sqrt K₁ * ‖u‖)
    (k₂ : ∀ u, ‖traceGraph T.c₂ Pt Ar Hm u‖ ≤ Real.sqrt K₂ * ‖u‖) :
    ‖twoTrace Pt Ar Hm T‖ ≤ Real.sqrt (K₁ + K₂) :=
  opNorm_two_le _ hK₁ hK₂ (fun u => norm_neckTraceReal_le_of Pt Ar Hm T.c₁ hK₁ k₁ u)
    (fun u => norm_neckTraceReal_le_of Pt Ar Hm T.c₂ hK₂ k₂ u)

/-- Generic: the two-chart trace is bounded by `√(K₁ + K₂)`. -/
theorem norm_tcTrace_le_of {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (Pt : ComplexFibreFiniteFramePartition 𝔛)
    (Ar : ComplexFibreSmoothAreaDensity 𝔛) (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (T : TwoChartCut 𝔛) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (k₁ : ∀ u, ‖traceGraph T.c₁ Pt Ar Hm u‖ ≤ Real.sqrt K₁ * ‖u‖)
    (k₂ : ∀ u, ‖traceGraph T.c₂ Pt Ar Hm u‖ ≤ Real.sqrt K₂ * ‖u‖) :
    ‖tcTrace Pt Ar Hm T‖ ≤ Real.sqrt (K₁ + K₂) :=
  opNorm_two_le _ hK₁ hK₂ (fun u => norm_neckTraceReal_le_of Pt Ar Hm T.c₁ hK₁ k₁ u)
    (fun u => norm_neckTraceReal_le_of Pt Ar Hm T.c₂ hK₂ k₂ u)

/-- Generic: a circle with a flat collar `H = |z|`, `A = |z|⁻²` on a fixed annulus
`[a, b] ∋ r₀` (`κ ≤ a`, `b ≤ ¼`, `κ ≤ 4`) satisfies the fixed-annulus trace bound. -/
theorem traceGraph_le_of_flat {a r₀ b κ K : ℝ} (ha : 0 < a) (hκa : κ ≤ a) (hb4 : b ≤ 1 / 4)
    (hκ4 : κ ≤ 4)
    (hb : ∀ {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
      {𝔛 : LineAtlas 𝔐} (P : ComplexFibreFiniteFramePartition 𝔛)
      (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
      (c : NeckCircle 𝔛), c.r₀ = r₀ →
      annulus a b ⊆ (complexFibreLineFrameChart 𝔛 c.j).target →
      (∀ z ∈ annulus a b, κ ≤ H.weight c.j z) →
      (∀ z ∈ annulus a b, κ ≤ A.weight c.j z * H.weight c.j z) →
      ∀ u, ‖traceGraph c P A H u‖ ≤ Real.sqrt K * ‖u‖)
    {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} (Pt : ComplexFibreFiniteFramePartition 𝔛)
    (Ar : ComplexFibreSmoothAreaDensity 𝔛) (Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (c : NeckCircle 𝔛) (hc : c.r₀ = r₀)
    (hsub : annulus a b ⊆ (complexFibreLineFrameChart 𝔛 c.j).target)
    (hA : ∀ z ∈ annulus a b, Ar.weight c.j z = (‖z‖ ^ 2)⁻¹)
    (hH : ∀ z ∈ annulus a b, Hm.weight c.j z = ‖z‖) :
    ∀ u, ‖traceGraph c Pt Ar Hm u‖ ≤ Real.sqrt K * ‖u‖ :=
  hb Pt Ar Hm c hc hsub
    (fun z hz => (flat_weight_bounds hκa ha hb4 hκ4 hz (hA z hz) (hH z hz)).1)
    (fun z hz => (flat_weight_bounds hκa ha hb4 hκ4 hz (hA z hz) (hH z hz)).2)

/-- **(iii) on the fibre side**: a trace bound `Γ` for `fibreForm … τ …`, uniform over all
`τ` with `8|τ| ≤ ρ₁`. -/
theorem fibreForm_trace_uniform {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) :
    ∃ Γ : ℝ, ∀ (τ : Parameter) (h₁ : 4 * ‖τ.value‖ < ρ₁), 8 * ‖τ.value‖ ≤ ρ₁ →
      ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ‖ ≤ Γ := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_traceGraph_bound (a := ρ₁ / 2) (r₀ := ρ₁) (b := (ρ₁ + ρ₂) / 2)
    (κ := ρ₁ / 2) (by positivity) (by linarith) (by linarith) (by positivity)
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_traceGraph_bound (a := (ρ₁ + ρ₂) / 2) (r₀ := ρ₂)
    (b := (ρ₂ + 1 / 4) / 2) (κ := ρ₁ / 2) (by positivity) (by linarith) (by linarith)
    (by positivity)
  refine ⟨Real.sqrt (K₁ + K₂), fun τ h₁ h8 => ?_⟩
  have hcol : ∀ {a b : ℝ}, 4 * ‖τ.value‖ ≤ a → b ≤ 1 / 4 → ∀ z ∈ annulus a b,
      4 * ‖τ.value‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 1 / 4 := fun ha hb z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  have ha₁ : 4 * ‖τ.value‖ ≤ ρ₁ / 2 := by linarith
  have ha₂ : 4 * ‖τ.value‖ ≤ (ρ₁ + ρ₂) / 2 := by linarith
  have e : (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).γ =
      twoTrace (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂) := rfl
  rw [e]
  refine norm_twoTrace_le_of _ _ _ _ hK₁ hK₂ ?_ ?_
  · refine traceGraph_le_of_flat (by positivity) le_rfl (by linarith) (by linarith) hb₁ _ _ _
      (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂).c₁ rfl
      (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts
        (hcol ha₁ (by linarith) z hz).1 (hcol ha₁ (by linarith) z hz).2)
      (fun z hz => flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol ha₁ (by linarith) z hz).1 (hcol ha₁ (by linarith) z hz).2)
      (fun z hz => flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol ha₁ (by linarith) z hz).1 (hcol ha₁ (by linarith) z hz).2)
  · refine traceGraph_le_of_flat (by positivity) (by linarith) (by linarith) (by linarith) hb₂
      _ _ _ (plumbingSpinTwoCircleCut B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂).c₂ rfl
      (fun z hz => collar_mem_target B τ S P e₁ e₂ he₁ he₂ hcharts
        (hcol ha₂ (by linarith) z hz).1 (hcol ha₂ (by linarith) z hz).2)
      (fun z hz => flatFibreSpinArea_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol ha₂ (by linarith) z hz).1 (hcol ha₂ (by linarith) z hz).2)
      (fun z hz => flatFibreSpinMetric_collar B τ S P e₁ e₂ he₁ he₂ hcharts A
        (hcol ha₂ (by linarith) z hz).1 (hcol ha₂ (by linarith) z hz).2)

/-- A flat collar `[√2 δ_L, ¼]` contains the fixed annulus `[r₀/2, (r₀+¼)/2]` once
`2√2 δ_L ≤ r₀`. -/
theorem flatCollar_fixed {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐]
    {𝔛 : LineAtlas 𝔐} {Ar : ComplexFibreSmoothAreaDensity 𝔛}
    {Hm : ComplexFibreSmoothLineCoefficientMetric 𝔛} (C : FlatCollar Ar Hm) {r₀ : ℝ}
    (hlo : 2 * C.lo ≤ r₀) (hhi : C.hi = 1 / 4) (hr : r₀ < 1 / 4) :
    annulus (r₀ / 2) ((r₀ + 1 / 4) / 2) ⊆ annulus C.lo C.hi := fun z hz =>
  ⟨by linarith [hz.1], by rw [hhi]; linarith [hz.2]⟩

/-- **(iii) on the capped side**: a trace bound `Γ` for `cappedForm … L …`, uniform over all
`L` with `2 √2 δ_L ≤ r₀` (`δ_L = capRadius L`). -/
theorem cappedForm_trace_uniform {r₀ : ℝ} (hr₀ : 0 < r₀) (h₂ : r₀ < 1 / 4) :
    ∃ Γ : ℝ, ∀ (L : ℝ) (h₁ : Real.sqrt 2 * capRadius L < r₀),
      2 * (Real.sqrt 2 * capRadius L) ≤ r₀ →
      ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).γ‖ ≤ Γ := by
  obtain ⟨K, hK, hb⟩ := exists_traceGraph_bound (a := r₀ / 2) (r₀ := r₀) (b := (r₀ + 1 / 4) / 2)
    (κ := r₀ / 2) (by positivity) (by linarith) (by linarith) (by positivity)
  refine ⟨Real.sqrt (K + K), fun L h₁ h2 => ?_⟩
  have e : (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).γ =
      tcTrace (spinAnalyticPartition P) (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)
        (matchedCappedCut B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂).toCut := rfl
  rw [e]
  have hC : ∀ (C : FlatCollar (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
      (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)) (h₁' : C.lo < r₀)
      (h₂' : r₀ < C.hi), 2 * C.lo ≤ r₀ → C.hi = 1 / 4 →
      ∀ u, ‖traceGraph (C.circle r₀ h₁' h₂') (spinAnalyticPartition P) _ _ u‖ ≤
        Real.sqrt K * ‖u‖ := fun C h₁' h₂' hlo hhi =>
    traceGraph_le_of_flat (by positivity) le_rfl (by linarith) (by linarith) hb _ _ _
      (C.circle r₀ h₁' h₂') rfl (fun z hz => C.sub (flatCollar_fixed C hlo hhi h₂ hz))
      (fun z hz => C.area z (flatCollar_fixed C hlo hhi h₂ hz))
      (fun z hz => C.metric z (flatCollar_fixed C hlo hhi h₂ hz))
  exact norm_tcTrace_le_of _ _ _ _ hK hK (hC _ _ _ h2 rfl) (hC _ _ _ h2 rfl)

/-- **(ii) on the fibre side.** -/
theorem fibreForm_closed (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) (u) :
    1 * ‖u‖ ^ 2 ≤ (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).q u u +
      ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).ι u‖ ^ 2 :=
  atlasClosedForm_closed _ _ _ _ _ _ u

/-- **(ii) on the capped side.** -/
theorem cappedForm_closed (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀)
    (h₂ : r₀ < 1 / 4) (u) :
    1 * ‖u‖ ^ 2 ≤ (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).q u u +
      ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).ι u‖ ^ 2 :=
  atlasClosedForm_closed _ _ _ _ _ _ u

end Families

end ArithCoh.Jorgenson.Gluing.UniformGap
