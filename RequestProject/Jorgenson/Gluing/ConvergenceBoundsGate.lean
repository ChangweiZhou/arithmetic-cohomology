module

public import RequestProject.Jorgenson.Gluing.ConvergenceGate
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsHeat
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsDtN

/-!
# T6 + T7: the gate `hdd` without the heat-coefficient hypotheses

**`matchedPair_hdd_of_comparison_noCoeff`** is `matchedPair_hdd_of_comparison` with the
hypotheses `hlead`, `hconst` **removed**: for every `m` in the eventual set of the domination
`hdom`, they follow from the Laplace identity and the domination
(`hlead_hconst_of_laplaceInputs`, T7), so no area / Euler characteristic bookkeeping of the four
surfaces is required.

**`pairComparison_of_gap`**: `PairComparison` with the **constant** `K`, `M` of
`ConvergenceBoundsDtN` from closedness/gap constants of the two forms and a Hilbert–Schmidt
Poisson operator of the fibre form at `λ = 1`; only `a`, `b` remain `λ`-dependent.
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
/-- **T6 + T7: the double-difference limit `hdd` from the DtN comparison alone** (no `hlead`,
`hconst`). -/
theorem matchedPair_hdd_of_comparison_noCoeff
    (hZ₁ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁)
    (hZ₀ : ∀ᶠ m in atTop, FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀)
    (hbase₁ : CitedInputs.BaseSpinNoHarmonic S₁ hcharts₁ A₁ P₁)
    (hbase₀ : CitedInputs.BaseSpinNoHarmonic S₀ hcharts₀ A₀ P₀)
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
  -- the per-`λ` Laplace inputs for each `m`
  have hS : ∀ m, FourSurfaceLaplaceInputs
      (plumbingSpinAnalyticPartition B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁)
      (flatFibreSpinArea B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁)
      (flatFibreSpinMetric B₁ (τ m) S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁)
      (plumbingSpinAnalyticPartition B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀)
      (flatFibreSpinArea B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀)
      (flatFibreSpinMetric B₀ (τ m) S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀)
      (spinAnalyticPartition P₁)
      (matchedCappedSpinArea B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m))
      (matchedCappedSpinMetric B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m))
      (spinAnalyticPartition P₀)
      (matchedCappedSpinArea B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m))
      (matchedCappedSpinMetric B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m))
      (F₁ m) (F₀ m) (C₁ m) (C₀ m) := by
    intro m lam hlam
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
  -- the heat coefficients cancel (T7) wherever the domination holds
  have hcoef : ∀ m, (∀ lam ∈ Ioi (0 : ℝ),
      2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam) →
      (fibreExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m)).leading -
        (fibreExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m)).leading -
        (cappedExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m)).leading +
        (cappedExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m)).leading = 0 ∧
      (fibreExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (τ m)).constantTerm -
        (fibreExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (τ m)).constantTerm -
        (cappedExpansion B₁ S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ (Lcap m)).constantTerm +
        (cappedExpansion B₀ S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ (Lcap m)).constantTerm = 0 :=
    fun m hm => hlead_hconst_of_laplaceInputs _ _ _ _ _ _ _ _ _ _ _ _ (hS m) hg
      fun lam hlam => (hbd m lam hlam).trans (hm lam hlam)
  -- the Laplace identity for each `m`
  have hid : ∀ m, FibreSpinNoHarmonic B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ →
      FibreSpinNoHarmonic B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ →
      (∀ lam ∈ Ioi (0 : ℝ),
        2 * (K m lam ^ 2 * a m lam * M m lam + K m lam * b m lam) ≤ g lam) →
      IntegrableOn (Φ m) (Ioi 0) ∧
      flatFibreSpinLogDet B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ -
        flatFibreSpinLogDet B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ -
        (matchedCappedBaseSpinLogDet B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ (Lcap m) -
          matchedCappedBaseSpinLogDet B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ (Lcap m)) =
      -(1 / 2) * ∫ lam in Ioi 0, Φ m lam := by
    intro m z₁ z₀ hm
    obtain ⟨hlead, hconst⟩ := hcoef m hm
    have i₁ := flatFibreSpinNoHarmonic_of_fibre B₁ (τ m) S₁ hcharts₁ A₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ z₁
    have i₀ := flatFibreSpinNoHarmonic_of_fibre B₀ (τ m) S₀ hcharts₀ A₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ z₀
    have i₁' := matchedCappedBaseSpinNoHarmonic_of_base B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁
      hbase₁ (Lcap m)
    have i₀' := matchedCappedBaseSpinNoHarmonic_of_base B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀
      hbase₀ (Lcap m)
    unfold FlatFibreSpinNoHarmonic at i₁ i₀
    unfold MatchedCappedBaseSpinNoHarmonic at i₁' i₀'
    unfold flatFibreSpinLogDet matchedCappedBaseSpinLogDet
    exact atlas_logDet_doubleDifference_eq_integral_kreinTrace _ _ _ _ _ _ _ _ _ _ _ _
      hlead hconst (hS m)
  have hev := (hZ₁.and hZ₀).and hdom
  refine tendsto_of_eq_neg_half_integral (Φ := Φ) (g := g)
    (hev.mono fun m hm => (hid m hm.1.1 hm.1.2 hm.2).2)
    (hev.mono fun m hm => (hid m hm.1.1 hm.1.2 hm.2).1.aestronglyMeasurable) hg
    (hdom.mono fun m hm lam hlam => (hbd m lam hlam).trans (hm lam hlam)) ?_
  intro lam hlam
  have h2 := (hlim lam hlam).const_mul 2
  rw [mul_zero] at h2
  exact squeeze_zero_norm (fun m => by rw [Real.norm_eq_abs]; exact hbd m lam hlam) h2

end Gate

/-! ### `PairComparison` from spectral-gap data -/

section GapComparison

variable {V B W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']

/-- **`PairComparison` with `λ`-independent `K`, `M` under spectral gaps.** -/
theorem pairComparison_of_gap (Ff : ClosedForm V B W) (Fc : ClosedForm V' B W')
    {cf δf cc δc K₀ : ℝ} (hcf : 0 < cf) (hδf : 0 < δf) (hcc : 0 < cc) (hδc : 0 < δc)
    (hclf : ∀ u, cf * ‖u‖ ^ 2 ≤ Ff.q u u + ‖Ff.ι u‖ ^ 2)
    (hgapf : ∀ u, δf * ‖Ff.ι u‖ ^ 2 ≤ Ff.q u u)
    (hclc : ∀ u, cc * ‖u‖ ^ 2 ≤ Fc.q u u + ‖Fc.ι u‖ ^ 2)
    (hgapc : ∀ u, δc * ‖Fc.ι u‖ ^ 2 ≤ Fc.q u u)
    (hKf : (1 + δf) * (‖Ff.γ‖ ^ 2 + 1) / (cf * δf) ≤ K₀)
    (hKc : (1 + δc) * (‖Fc.γ‖ ^ 2 + 1) / (cc * δc) ≤ K₀)
    (hP : IsHilbertSchmidt (Ff.P 1)) {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (U : B ≃ₗᵢ[ℝ] B) (ha : ‖Ff.R lam - conjL U (Fc.R lam)‖ ≤ a)
    (hb : traceNorm (deriv Ff.R lam - conjL U (deriv Fc.R lam)) ≤ b) :
    PairComparison Ff Fc lam hlam K₀ ((2 + 1 / δf) ^ 2 * hsNorm (Ff.P 1) ^ 2) a b :=
  ⟨(Ff.norm_dtnInv_le_of_gap hcf hδf hclf hgapf hlam).trans hKf,
    (Fc.norm_dtnInv_le_of_gap hcc hδc hclc hgapc hlam).trans hKc,
    Ff.traceNorm_deriv_R_le_of_gap hδf hgapf one_pos hlam hP, U, ha, hb⟩

end GapComparison

end ArithCoh.Jorgenson.Gluing.Convergence
