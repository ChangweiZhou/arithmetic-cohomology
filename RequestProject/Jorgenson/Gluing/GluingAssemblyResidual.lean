module

public import RequestProject.Jorgenson.Gluing.GluingAssemblyPair
public import RequestProject.Jorgenson.Gluing.CappedInputsDtN

/-!
# Gluing assembly, part 5: the named residuals and `hdd` from them

For one surface of a pair (base data `B, S, A, P, e₁, e₂`), common parameters `τ_m → 0` and a
fixed cap cut radius `r₀`, with the **matched fibre radii** `ρ₁ = |τ_m|/r₀`, `ρ₂ = r₀`:

* `FibreUniformGapMatched`: a spectral gap `δ > 0` of the flat-neck fibre forms, uniform in `m`;
* `CappedUniformGap`: a spectral gap `δ > 0` of the matched capped forms, uniform in large `L`;
* `FibreUniformTraceMatched`: a bound `‖γ‖ ≤ Γ` on the fibre trace maps, uniform in `m`;
* `FibreUniformOutsideHSMatched`: a bound `D` on the outside diagonal sum
  `Σ_k ⟪(R_out(1) − R_out(½)) b_k, b_k⟫` of the fibre, uniform in `m` (hence `‖P_f(1)‖_HS`
  uniformly bounded, `fibreForm_hsNorm_P_one_sq_le`);
`CapPairDtNIdentity` (`GluingAssemblyMatched`, the DtN of the matched cap pair is the explicit
cap inner DtN) is **discharged**: `capPairDtNIdentity_holds` (from `matchedCapPair_R_eq_capDiskOp`
of `CappedInputsDtN`).

`MatchedGluingResiduals` bundles the four residuals. **`matchedPair_hdd_of_residuals`**: the gate limit
`hdd` of a pair from `h⁰ = 0` on the fibres (eventually) and bases, `τ_m → 0`, `L_m → ∞`, and
`MatchedGluingResiduals` for both members.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real InnerProductSpace
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv ArithCoh.Jorgenson.Gluing.UniformGap
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.CapModeExist

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.GluingAssembly

section Residuals

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (τ : ℕ → Parameter) (r₀ : ℝ)

/-- **Residual (uniform gap, fibre side).** The flat-neck NS fibre forms at the matched radii
(`ρ₁ = |τ_m|/r₀`, `ρ₂ = r₀`) have a common spectral gap: `δ ‖ι u‖² ≤ q(u,u)` with one `δ > 0`
for all large `m` (the form-level `λ₁(D*D) ≥ δ` uniformly as the neck degenerates). -/
def FibreUniformGapMatched : Prop :=
  ∃ δ, 0 < δ ∧ ∀ᶠ m in atTop, ∀ (h₁ : 4 * ‖(τ m).value‖ < ‖(τ m).value‖ / r₀)
    (h₁₂ : ‖(τ m).value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4) (u),
    δ * ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ (τ m) h₁ h₁₂ h₂).ι u‖ ^ 2 ≤
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ (τ m) h₁ h₁₂ h₂).q u u

/-- **Residual (uniform gap, capped side).** The matched capped forms (cap length `L`, cut
radius `r₀`) have a common spectral gap `δ > 0` for all large `L`. -/
def CappedUniformGap : Prop :=
  ∃ δ, 0 < δ ∧ ∀ᶠ L in atTop, ∀ (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4) (u),
    δ * ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).ι u‖ ^ 2 ≤
      (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).q u u

/-- **Residual (uniform trace bound, fibre side, matched radii).** The two-circle trace maps of
the fibre forms at the matched radii are uniformly bounded. (`fibreForm_trace_uniform` covers a
*fixed* inner radius `ρ₁`; here `ρ₁ = |τ_m|/r₀ → 0`, the circle `|w| = r₀` of the other chart.) -/
def FibreUniformTraceMatched : Prop :=
  ∃ Γ, ∀ᶠ m in atTop, ∀ (h₁ : 4 * ‖(τ m).value‖ < ‖(τ m).value‖ / r₀)
    (h₁₂ : ‖(τ m).value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4),
    ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ (τ m) h₁ h₁₂ h₂).γ‖ ≤ Γ

/-- **Residual (uniform Hilbert–Schmidt bound, fibre side, matched radii).** The outside diagonal
sum `Σ_k ⟪(R_out(1) − R_out(½)) b_k, b_k⟫` of the NS fibre at the matched radii is bounded by
one `D ≥ 0` for all large `m` (by `fibreForm_hsNorm_P_one_sq_le` this bounds `‖P_f(1)‖_HS`). -/
def FibreUniformOutsideHSMatched : Prop :=
  ∃ D, 0 ≤ D ∧ ∀ᶠ m in atTop, ∀ (h₁ : 4 * ‖(τ m).value‖ < ‖(τ m).value‖ / r₀)
    (h₁₂ : ‖(τ m).value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4),
    ∑' k, ENNReal.ofReal
      ⟪((nsOutside B (τ m) S P e₁ e₂ he₁ he₂ hcharts A
            (plumbingSpinAnalyticPartition B (τ m) S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R 1 -
          (nsOutside B (τ m) S P e₁ e₂ he₁ he₂ hcharts A
            (plumbingSpinAnalyticPartition B (τ m) S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂).R
            (1 / 2)) (twoCircleBasis k), twoCircleBasis k⟫_ℝ ≤ ENNReal.ofReal D

omit τ in
/-- **`CapPairDtNIdentity` holds** (`matchedCapPair_R_eq_capDiskOp` of `CappedInputsDtN`,
`capDiskOp_eq_capInnerDtN`, `capRobin_eq_robin`). -/
theorem capPairDtNIdentity_holds : CapPairDtNIdentity B S hcharts A P e₁ e₂ he₁ he₂ r₀ := by
  refine Eventually.of_forall fun L h₁ h₂ μ hμ => ?_
  rw [CappedInputs.matchedCapPair_R_eq_capDiskOp B S hcharts A e₁ e₂ he₁ he₂ P L
    (spinAnalyticPartition P) h₁ h₂ hμ, capDiskOp_eq_capInnerDtN hμ h₁]
  have e : (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₀)).robin =
      capRobin (capRadius_pos L) μ := funext fun n =>
    (capRobin_eq_robin (capRadius_pos L) hμ.le (Real.log r₀) n).symm
  rw [e]

/-- **The residual analytic inputs of the gluing limit for one surface**: uniform gaps (fibre and
capped), uniform fibre trace bound and uniform fibre outside HS bound at the matched radii. -/
structure MatchedGluingResiduals : Prop where
  gapF : FibreUniformGapMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀
  gapC : CappedUniformGap B S hcharts A P e₁ e₂ he₁ he₂ r₀
  traceF : FibreUniformTraceMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀
  hsF : FibreUniformOutsideHSMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀

end Residuals

/-! ### `hdd` from the residuals -/

section Pair

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₁ : BaseCharts X₁) (S₁ : FiniteHolAtlas X₁)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (P₁ : SpinAtlas S₁) (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first)
  (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (B₀ : BaseCharts X₀) (S₀ : FiniteHolAtlas X₀)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (P₀ : SpinAtlas S₀) (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first)
  (he₂₀ : S₀.chart e₂₀ = B₀.second)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The gate limit `hdd` of one pair from the named residuals.** For common parameters
`τ_m → 0`, cap lengths `L_m → ∞`, any cap cut radius `0 < r₀ < ¼`, `h⁰ = 0` on the fibres
(eventually) and on the two bases, and `MatchedGluingResiduals` for both members:
`Σ± log det → 0`. -/
theorem matchedPair_hdd_of_residuals (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) (Lcap : ℕ → ℝ)
    (hL : Tendsto Lcap atTop atTop) {r₀ : ℝ} (hr₀ : 0 < r₀) (h₂ : r₀ < 1 / 4)
    (hZ₁ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hZ₀ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (R₁ : MatchedGluingResiduals B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ τ r₀)
    (R₀ : MatchedGluingResiduals B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ τ r₀) :
    Tendsto (fun m =>
      flatFibreSpinLogDet B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m)))
      atTop (𝓝 0) := by
  obtain ⟨δf₁, hδf₁, Gf₁⟩ := R₁.gapF
  obtain ⟨δf₀, hδf₀, Gf₀⟩ := R₀.gapF
  obtain ⟨δc₁, hδc₁, Gc₁⟩ := R₁.gapC
  obtain ⟨δc₀, hδc₀, Gc₀⟩ := R₀.gapC
  obtain ⟨Γf₁, Tf₁⟩ := R₁.traceF
  obtain ⟨Γf₀, Tf₀⟩ := R₀.traceF
  obtain ⟨D₁, hD₁, H₁⟩ := R₁.hsF
  obtain ⟨D₀, hD₀, H₀⟩ := R₀.hsF
  obtain ⟨Γc₁, Tc₁⟩ := cappedForm_trace_uniform B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hr₀ h₂
  obtain ⟨Γc₀, Tc₀⟩ := cappedForm_trace_uniform B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hr₀ h₂
  have hℓ' := tendsto_matched_length hτ hr₀
  have hT' := tendsto_capCutLength hL hr₀
  have hcap : ∀ᶠ m in atTop, 2 * (Real.sqrt 2 * capRadius (Lcap m)) < r₀ := by
    have h := (tendsto_capRadius.comp hL).const_mul (2 * Real.sqrt 2)
    rw [mul_zero] at h
    filter_upwards [h.eventually (gt_mem_nhds hr₀)] with m hm
    simpa [Function.comp_def, mul_assoc] using hm
  have hsmall : ∀ᶠ m in atTop, ‖(τ m).value‖ < r₀ ^ 2 := by
    have h := hτ.norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (pow_pos hr₀ 2))
  have E := Gf₁.and (Gf₀.and (Tf₁.and (Tf₀.and (H₁.and (H₀.and ((hL.eventually Gc₁).and
    ((hL.eventually Gc₀).and ((hL.eventually (capPairDtNIdentity_holds B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ r₀)).and ((hL.eventually (capPairDtNIdentity_holds B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ r₀)).and
    (hcap.and (hsmall.and ((hℓ'.eventually_ge_atTop 8).and (hT'.eventually_ge_atTop 4)))))))))))))
  obtain ⟨N, hN⟩ := eventually_atTop.1 E
  have hmN : ∀ m, N ≤ m + N := fun m => Nat.le_add_left N m
  have hρ₁ : ∀ m, 4 * ‖(τ m).value‖ < ‖(τ m).value‖ / r₀ := fun m => by
    have hτm := norm_pos_iff.2 (τ m).nonzero
    rw [lt_div_iff₀ hr₀]; nlinarith
  have hρ₁₂ : ∀ m, ‖(τ (m + N)).value‖ / r₀ < r₀ := fun m => by
    have := (hN _ (hmN m)).2.2.2.2.2.2.2.2.2.2.2.1
    rw [div_lt_iff₀ hr₀]; nlinarith
  have hcapN : ∀ m, 2 * (Real.sqrt 2 * capRadius (Lcap (m + N))) < r₀ := fun m =>
    (hN _ (hmN m)).2.2.2.2.2.2.2.2.2.2.1
  have hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap (m + N)) < r₀ := fun m => by
    have := hcapN m
    have := sqrt_two_mul_capRadius_pos (Lcap (m + N))
    linarith
  set δ₀ := min (min δf₁ δf₀) (min δc₁ δc₀) with hδ₀
  have hδ₀pos : 0 < δ₀ := lt_min (lt_min hδf₁ hδf₀) (lt_min hδc₁ hδc₀)
  set Γ := max (max Γf₁ Γf₀) (max Γc₁ Γc₀) with hΓ
  set Pi₀ := max (Real.sqrt (2 * (D₁ + 2 * π * annulusHSConst)))
    (Real.sqrt (2 * (D₀ + 2 * π * annulusHSConst))) with hPi
  have hPi₁ : ∀ m, hsNorm ((fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ (m + N))
      (hρ₁ (m + N)) (hρ₁₂ m) h₂).P 1) ≤ Pi₀ := by
    intro m
    have h := fibreForm_hsNorm_P_one_sq_le B₁ (τ (m + N)) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁
      (plumbingSpinAnalyticPartition B₁ (τ (m + N)) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)
      (hρ₁ (m + N)) (hρ₁₂ m) h₂ hD₁ ((hN _ (hmN m)).2.2.2.2.1 (hρ₁ (m + N)) (hρ₁₂ m) h₂)
    exact (le_abs_self _).trans ((Real.abs_le_sqrt h).trans (le_max_left _ _))
  have hPi₀ : ∀ m, hsNorm ((fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ (m + N))
      (hρ₁ (m + N)) (hρ₁₂ m) h₂).P 1) ≤ Pi₀ := by
    intro m
    have h := fibreForm_hsNorm_P_one_sq_le B₀ (τ (m + N)) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀
      (plumbingSpinAnalyticPartition B₀ (τ (m + N)) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)
      (hρ₁ (m + N)) (hρ₁₂ m) h₂ hD₀ ((hN _ (hmN m)).2.2.2.2.2.1 (hρ₁ (m + N)) (hρ₁₂ m) h₂)
    exact (le_abs_self _).trans ((Real.abs_le_sqrt h).trans (le_max_right _ _))
  have key := matchedPair_hdd_core B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁
    B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (fun m => τ (m + N)) (fun m => Lcap (m + N)) h₂
    (fun m => hρ₁ (m + N)) hρ₁₂ hr₁
    ((tendsto_add_atTop_nat N).eventually hZ₁) ((tendsto_add_atTop_nat N).eventually hZ₀)
    hbase₁ hbase₀
    (fun m => (hN _ (hmN m)).2.2.2.2.2.2.2.2.1 (hr₁ m) h₂)
    (fun m => (hN _ (hmN m)).2.2.2.2.2.2.2.2.2.1 (hr₁ m) h₂)
    hδ₀pos
    (fun m u => gap_mono _ ((min_le_left _ _).trans (min_le_left _ _))
      ((hN _ (hmN m)).1 (hρ₁ (m + N)) (hρ₁₂ m) h₂) u)
    (fun m u => gap_mono _ ((min_le_left _ _).trans (min_le_right _ _))
      ((hN _ (hmN m)).2.1 (hρ₁ (m + N)) (hρ₁₂ m) h₂) u)
    (fun m u => gap_mono _ ((min_le_right _ _).trans (min_le_left _ _))
      ((hN _ (hmN m)).2.2.2.2.2.2.1 (hr₁ m) h₂) u)
    (fun m u => gap_mono _ ((min_le_right _ _).trans (min_le_right _ _))
      ((hN _ (hmN m)).2.2.2.2.2.2.2.1 (hr₁ m) h₂) u)
    (fun m => ((hN _ (hmN m)).2.2.1 (hρ₁ (m + N)) (hρ₁₂ m) h₂).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
    (fun m => ((hN _ (hmN m)).2.2.2.1 (hρ₁ (m + N)) (hρ₁₂ m) h₂).trans
      ((le_max_right _ _).trans (le_max_left _ _)))
    (fun m => (Tc₁ (Lcap (m + N)) (hr₁ m) (hcapN m).le).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    (fun m => (Tc₀ (Lcap (m + N)) (hr₁ m) (hcapN m).le).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
    hPi₁ hPi₀
    (fun m => (hN _ (hmN m)).2.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun m => (hN _ (hmN m)).2.2.2.2.2.2.2.2.2.2.2.2.2)
    (hℓ'.comp (tendsto_add_atTop_nat N)) (hT'.comp (tendsto_add_atTop_nat N))
  exact (tendsto_add_atTop_iff_nat N).1 key

end Pair

end ArithCoh.Jorgenson.Gluing.GluingAssembly
