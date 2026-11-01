module

public import RequestProject.Jorgenson.Gluing.ConvergenceCappedInputs
public import RequestProject.Jorgenson.Gluing.ConvergenceTrace
public import RequestProject.Jorgenson.Gluing.ConvergenceLaplace
public import RequestProject.Jorgenson.Gluing.GateCleanupZeroModes

/-!
# T6, part 3: the double-difference limit `hdd` of the matched gate from the DtN comparison

For the pair (fibres `X_{1,τ}`, `X_{0,τ}` at `τ = τ_m`; matched capped bases at cap length
`L = Lcap m`), with the four two-circle Krein forms

* `fibreForm … τ … ρ₁ ρ₂` (`plumbingSpinTwoCircleClosedForm`, partition and metric of
  `flatFibreSpinLogDet`), and
* `cappedForm … L … r₀` (`matchedCappedTwoCircleClosedForm`, partition and metric of
  `matchedCappedBaseSpinLogDet`),

**`matchedPair_hdd_of_comparison`** proves the limit statement `hdd` of
`theorem312Compact_of_flatMatchedCapDoubleDifference` / `GluingGateMatched.hdd` from:

1. `h⁰ = 0`: eventually on the (grafted) fibres (`FibreSpinNoHarmonic`, as in the gate) and on
   the two bases (`CitedInputs.BaseSpinNoHarmonic`), transported to the flat-neck fibres and the
   matched capped bases by metric independence (`flatFibreSpinNoHarmonic_of_fibre`,
   `matchedCappedBaseSpinNoHarmonic_of_base`);
2. the heat-coefficient cancellations `hlead`, `hconst` (area and Euler characteristic, T7);
3. the Dirichlet cancellation `hδ` (T5) for **every** choice of spectral inputs;
4. the per-`(m, λ)` **DtN comparison** `PairComparison` of each fibre form with the capped form of
   the same base: a unitary `U` identifying the boundaries (`X°` isometry) with
   `‖R_fib(λ) − U R_cap(λ) U⁻¹‖ ≤ a`, `‖R′_fib(λ) − U R′_cap(λ) U⁻¹‖₁ ≤ b`, uniform
   invertibility `‖R(λ)⁻¹‖ ≤ K` and `‖R′_fib(λ)‖₁ ≤ M`;
5. `K² a M + K b → 0` pointwise in `λ > 0` and `2 (K² a M + K b) ≤ g` with `g` integrable.

The spectral inputs on the four forms are unconditional (`nsFibre_kreinSpectralInputs_uncond`,
`matchedCapped_kreinSpectralInputs_uncond`), as is nuclearity of `R′` (`nsTwoCircle_trace_identity`,
`matchedCapped_trace_identity`). The chain:

`Σ± log det(m) = −½ ∫₀^∞ Φ_m` (`atlas_logDet_doubleDifference_eq_integral_kreinTrace`),
`Φ_m(λ) = [Tr_{fib₁} − Tr_{cap₁}] − [Tr_{fib₀} − Tr_{cap₀}]`,
`|Φ_m(λ)| ≤ 2 (K² a M + K b)` (`ClosedForm.abs_trace_dtnInv_deriv_sub_le`, both pairs),
dominated convergence (`tendsto_of_eq_neg_half_integral`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

/-! ### The per-`(m, λ)` comparison hypothesis -/

section Comparison

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-- **DtN comparison at `λ`** of a fibre form `Ff` with a capped form `Fc` on the same boundary
space: uniform invertibility `‖R(λ)⁻¹‖ ≤ K` for both, `‖R′_f(λ)‖₁ ≤ M`, and a unitary `U`
(the `X°` identification of the boundary circles) with `‖R_f − U R_c U⁻¹‖ ≤ a` and
`‖R′_f − U R′_c U⁻¹‖₁ ≤ b`. -/
def PairComparison (Ff : ClosedForm V B W) (Fc : ClosedForm V' B W') (lam : ℝ) (hlam : 0 < lam)
    (K M a b : ℝ) : Prop :=
  ‖(Ff.toFormData lam hlam).dtnInv‖ ≤ K ∧ ‖(Fc.toFormData lam hlam).dtnInv‖ ≤ K ∧
    traceNorm (deriv Ff.R lam) ≤ M ∧
    ∃ U : B ≃ₗᵢ[ℝ] B, ‖Ff.R lam - conjL U (Fc.R lam)‖ ≤ a ∧
      traceNorm (deriv Ff.R lam - conjL U (deriv Fc.R lam)) ≤ b

theorem PairComparison.abs_kreinTrace_sub_le {Ff : ClosedForm V B W} {Fc : ClosedForm V' B W'}
    {lam : ℝ} {hlam : 0 < lam} {K M a b : ℝ} (h : PairComparison Ff Fc lam hlam K M a b)
    (hf : IsNuclear (deriv Ff.R lam)) (hc : IsNuclear (deriv Fc.R lam)) :
    |kreinTrace Ff lam - kreinTrace Fc lam| ≤ K ^ 2 * a * M + K * b := by
  obtain ⟨hKf, hKc, hM, U, ha, hb⟩ := h
  rw [kreinTrace_of_pos _ hlam, kreinTrace_of_pos _ hlam]
  exact ClosedForm.abs_trace_dtnInv_deriv_sub_le Ff Fc hlam U hf hc hKf hKc hM ha hb

end Comparison

/-! ### The four forms of the matched pair -/

section Forms

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **The fibre form**: the NS two-circle form of the flat-neck fibre at `τ`, with the partition
and spin metric of `flatFibreSpinLogDet`. -/
abbrev fibreForm (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
    (h₂ : ρ₂ < 1 / 4) :=
  plumbingSpinTwoCircleClosedForm B τ S P e₁ e₂ he₁ he₂ hcharts ρ₁ ρ₂ h₁ h₁₂ h₂
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

/-- **The capped form**: the two-chart form of the matched capped base at cap length `L`, with
the partition and spin metric of `matchedCappedBaseSpinLogDet`. -/
abbrev cappedForm (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4) :=
  matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ (spinAnalyticPartition P)

/-- The two-term heat expansion of the flat-neck fibre spin Laplacian. -/
abbrev fibreExpansion (τ : Parameter) :=
  complexFibreIntegratedHeatTwoTermExpansion (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
    (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
    (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)

/-- The two-term heat expansion of the matched capped base spin Laplacian. -/
abbrev cappedExpansion (L : ℝ) :=
  complexFibreIntegratedHeatTwoTermExpansion (spinLineAtlas P) (spinAnalyticPartition P)
    (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
    (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)

theorem fibreForm_isNuclear_deriv (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁)
    (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) {lam : ℝ} (hlam : 0 < lam) :
    IsNuclear (deriv (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R lam) :=
  (nsTwoCircle_trace_identity B τ S P e₁ e₂ he₁ he₂ hcharts A _ h₁ h₁₂ h₂ hlam).2.1

theorem cappedForm_isNuclear_deriv (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀)
    (h₂ : r₀ < 1 / 4) {lam : ℝ} (hlam : 0 < lam) :
    IsNuclear (deriv (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).R lam) :=
  (matchedCapped_trace_identity B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ _ hlam).2.1

end Forms

/-! ### The limit `hdd` -/

section Gate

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
  (τ : ℕ → Parameter) (Lcap : ℕ → ℝ)
  {ρ₁ ρ₂ : ℕ → ℝ} (hρ₁ : ∀ m, 4 * ‖(τ m).value‖ < ρ₁ m) (hρ₁₂ : ∀ m, ρ₁ m < ρ₂ m)
  (hρ₂ : ∀ m, ρ₂ m < 1 / 4)
  {r₀ : ℝ} (hr₁ : ∀ m, Real.sqrt 2 * capRadius (Lcap m) < r₀) (hr₂ : r₀ < 1 / 4)

set_option maxHeartbeats 4000000 in
/-- **T6: the double-difference limit `hdd` of the matched gate from the DtN comparison.** -/
theorem matchedPair_hdd_of_comparison
    (hZ₁ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hZ₀ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
    (hlead : ∀ m, (fibreExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m)).leading -
        (fibreExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m)).leading -
        (cappedExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m)).leading +
        (cappedExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m)).leading = 0)
    (hconst : ∀ m, (fibreExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m)).constantTerm -
        (fibreExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m)).constantTerm -
        (cappedExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m)).constantTerm +
        (cappedExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m)).constantTerm = 0)
    (hδ : ∀ m lam (hlam : 0 < lam)
      (T₁ : KreinSpectralInputs
        (fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)) lam hlam)
      (T₀ : KreinSpectralInputs
        (fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)) lam hlam)
      (T₁' : KreinSpectralInputs
        (cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m) hr₂) lam hlam)
      (T₀' : KreinSpectralInputs
        (cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m) hr₂) lam hlam),
      ∀ t, 0 < t → spectralTrace T₁.m t - spectralTrace T₀.m t - spectralTrace T₁'.m t +
        spectralTrace T₀'.m t = 0)
    (K M a b : ℕ → ℝ → ℝ) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0))
    (hcmp₁ : ∀ m lam (hlam : 0 < lam), PairComparison
      (fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m))
      (cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m) hr₂) lam hlam
      (K m lam) (M m lam) (a m lam) (b m lam))
    (hcmp₀ : ∀ m lam (hlam : 0 < lam), PairComparison
      (fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m))
      (cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m) hr₂) lam hlam
      (K m lam) (M m lam) (a m lam) (b m lam))
    (hdom : ∀ᶠ m in atTop, ∀ lam ∈ Ioi (0 : ℝ),
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam)
    (hlim : ∀ lam ∈ Ioi (0 : ℝ), Tendsto
      (fun m => K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) atTop (𝓝 0)) :
    Tendsto (fun m =>
      flatFibreSpinLogDet B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m)))
      atTop (𝓝 0) := by
  set F₁ := fun m => fibreForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)
  set F₀ := fun m => fibreForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)
  set C₁ := fun m => cappedForm B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m) hr₂
  set C₀ := fun m => cappedForm B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m) hr₂
  set Φ : ℕ → ℝ → ℝ := fun m lam => kreinTrace (F₁ m) lam - kreinTrace (F₀ m) lam -
    kreinTrace (C₁ m) lam + kreinTrace (C₀ m) lam with hΦ
  -- the Laplace identity for each `m`
  have hid : ∀ m, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ →
      FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ →
      IntegrableOn (Φ m) (Ioi 0) ∧
      flatFibreSpinLogDet B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m)) =
      -(1 / 2) * ∫ lam in Ioi 0, Φ m lam := by
    intro m z₁ z₀
    have i₁ := flatFibreSpinNoHarmonic_of_fibre B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ z₁
    have i₀ := flatFibreSpinNoHarmonic_of_fibre B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ z₀
    have i₁' := matchedCappedBaseSpinNoHarmonic_of_base B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁
      hbase₁ (Lcap m)
    have i₀' := matchedCappedBaseSpinNoHarmonic_of_base B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀
      hbase₀ (Lcap m)
    unfold FlatFibreSpinNoHarmonic at i₁ i₀
    unfold MatchedCappedBaseSpinNoHarmonic at i₁' i₀'
    unfold flatFibreSpinLogDet matchedCappedBaseSpinLogDet
    refine atlas_logDet_doubleDifference_eq_integral_kreinTrace _ _ _ _ _ _ _ _ _ _ _ _
      (hlead m) (hconst m) ?_
    intro lam hlam
    obtain ⟨T₁, h₁⟩ := nsFibre_kreinSpectralInputs_uncond B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁
      hcharts₁ A₁ (plumbingSpinAnalyticPartition B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)
      (hρ₁ m) (hρ₁₂ m) (hρ₂ m) hlam
    obtain ⟨T₀, h₀⟩ := nsFibre_kreinSpectralInputs_uncond B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀
      hcharts₀ A₀ (plumbingSpinAnalyticPartition B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)
      (hρ₁ m) (hρ₁₂ m) (hρ₂ m) hlam
    obtain ⟨T₁', h₁'⟩ := matchedCapped_kreinSpectralInputs_uncond B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁
      he₁₁ he₂₁ P₁ (Lcap m) (hr₁ m) hr₂ (spinAnalyticPartition P₁) hlam
    obtain ⟨T₀', h₀'⟩ := matchedCapped_kreinSpectralInputs_uncond B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀
      he₁₀ he₂₀ P₀ (Lcap m) (hr₁ m) hr₂ (spinAnalyticPartition P₀) hlam
    exact ⟨T₁, T₀, T₁', T₀', h₁, h₀, h₁', h₀', hδ m lam hlam T₁ T₀ T₁' T₀'⟩
  -- the pointwise bound
  have hbd : ∀ m, ∀ lam ∈ Ioi (0 : ℝ),
      |Φ m lam| ≤ 2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) := by
    intro m lam hlam
    have p₁ := (hcmp₁ m lam hlam).abs_kreinTrace_sub_le
      (fibreForm_isNuclear_deriv B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)
        hlam)
      (cappedForm_isNuclear_deriv B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m) (hr₁ m) hr₂
        hlam)
    have p₀ := (hcmp₀ m lam hlam).abs_kreinTrace_sub_le
      (fibreForm_isNuclear_deriv B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m) (hρ₁ m) (hρ₁₂ m) (hρ₂ m)
        hlam)
      (cappedForm_isNuclear_deriv B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m) (hr₁ m) hr₂
        hlam)
    have e : Φ m lam = (kreinTrace (F₁ m) lam - kreinTrace (C₁ m) lam) -
        (kreinTrace (F₀ m) lam - kreinTrace (C₀ m) lam) := by simp only [hΦ]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  have hev := hZ₁.and hZ₀
  refine tendsto_of_eq_neg_half_integral (Φ := Φ) (g := g)
    (hev.mono fun m hm => (hid m hm.1 hm.2).2)
    (hev.mono fun m hm => (hid m hm.1 hm.2).1.aestronglyMeasurable) hg
    (hdom.mono fun m hm lam hlam => (hbd m lam hlam).trans (hm lam hlam)) ?_
  intro lam hlam
  have h2 := (hlim lam hlam).const_mul 2
  rw [mul_zero] at h2
  exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hbd m lam hlam) h2

end Gate

end ArithCoh.Jorgenson.Gluing.Convergence
