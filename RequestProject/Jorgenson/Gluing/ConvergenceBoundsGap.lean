module

public import RequestProject.Jorgenson.Gluing.ConvergenceGate
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsDtN
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# T6 estimates, part 3: `h⁰ = 0` gives a spectral gap, hence per-`m` constants `K`, `M`

* `spectralTrace_tendsto_zero`: with all eigenvalues positive, `θ(t) → 0` as `t → ∞`;
* `KreinSpectralInputs.ℓ_zero_pos`: if the closed-form heat trace is twice an AtlasPort heat
  trace with no zero modes, the lowest closed-form eigenvalue `ℓ₀` is positive;
* `KreinSpectralInputs.gap`: `ℓ₀ ‖ι u‖² ≤ q(u,u)` (`ClosedForm.gap_of_eigenbasis`);
* **`fibreForm_exists_gap`**, **`cappedForm_exists_gap`**: the fibre form (under
  `FibreSpinNoHarmonic`) and the matched capped form (under `BaseSpinNoHarmonic`) have a spectral
  gap `δ > 0`;
* **`fibreForm_uniform_K_M`**, **`cappedForm_uniform_K`**: hence for each fixed `m` there are
  constants `K`, `M` with `‖R(λ)⁻¹‖ ≤ K` and `‖R′(λ)‖₁ ≤ M` for **all** `λ > 0`.

What remains open is the **uniformity of these constants in `m`** (`τ_m → 0`, `L_m → ∞`): a lower
bound on the gap `δ_m`, on the closedness constant, and an upper bound on `‖P_m(1)‖_HS` and
`‖γ_m‖` independent of `m`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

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

/-! ### Abstract -/

/-- With all eigenvalues positive, the heat trace tends to `0` as `t → ∞`. -/
theorem spectralTrace_tendsto_zero {ι : Type*} {e : ι → ℝ} (hpos : ∀ i, 0 < e i)
    (hsum : Summable fun i => Real.exp (-1 * e i)) :
    Tendsto (spectralTrace e) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun t i => Real.exp (-t * e i)) (g := fun _ => (0 : ℝ)) hsum
    (fun i => by
      have h1 : Tendsto (fun t : ℝ => -t * e i) atTop atBot := by
        have := tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (hpos i))
        refine this.congr fun t => ?_
        simp [neg_mul]
      exact Real.tendsto_exp_atBot.comp h1)
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht i
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by nlinarith [hpos i]))
  have h' : Tendsto (fun t => ∑' k, Real.exp (-t * e k)) atTop
      (𝓝 (∑' k : ι, (fun _ => (0 : ℝ)) k)) := h
  rw [tsum_zero] at h'
  exact h'

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **`h⁰ = 0` gives `ℓ₀ > 0`.** -/
theorem _root_.ArithCoh.Jorgenson.Gluing.SpectralInputs.KreinSpectralInputs.ℓ_zero_pos {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) {ι : Type*} {e : ι → ℝ} (C : SpectralControl e)
    [IsEmpty (ZeroIndex e)] (h : ∀ t, 0 < t → spectralTrace S.ℓ t = 2 * spectralTrace e t) :
    0 < S.ℓ 0 := by
  by_contra hneg
  have h0 : S.ℓ 0 = 0 := le_antisymm (not_lt.1 hneg) (S.hℓ0 0)
  have hpos : ∀ i, 0 < e i := fun i =>
    lt_of_le_of_ne (C.eigenvalue_nonneg i) fun h' => IsEmpty.false (α := ZeroIndex e) ⟨i, h'.symm⟩
  have hT := spectralTrace_tendsto_zero hpos (C.heat_summable 1 one_pos)
  have hge : ∀ t, 0 < t → 1 ≤ 2 * spectralTrace e t := by
    intro t ht
    rw [← h t ht]
    have := (S.hθ t ht).le_tsum 0 (fun j _ => (Real.exp_pos _).le)
    rw [h0, mul_zero, Real.exp_zero] at this
    exact this
  have hev : ∀ᶠ t in atTop, spectralTrace e t < 1 / 2 := hT.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t, ht1, ht2⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have := hge t ht2
  linarith

/-- **The spectral gap of a closed form with Krein spectral inputs**: `ℓ₀ ‖ι u‖² ≤ q(u,u)`. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.SpectralInputs.KreinSpectralInputs.gap {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) (u : V) : S.ℓ 0 * ‖F.ι u‖ ^ 2 ≤ F.q u u :=
  F.gap_of_eigenbasis hs S.b S.ℓ (S.hℓ0 0) (fun j => S.hℓ (Nat.zero_le j)) S.hG u

/-- Uniform `K`, `M` for a closed form with a gap, a closedness constant and `P(1)` HS. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.exists_uniform_K_M (F : ClosedForm V B H) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) (hP : IsHilbertSchmidt (F.P 1)) :
    ∃ K M : ℝ, ∀ lam (hlam : 0 < lam),
      ‖(F.toFormData lam hlam).dtnInv‖ ≤ K ∧ traceNorm (deriv F.R lam) ≤ M := by
  obtain ⟨c, hc, hcl⟩ := F.closed
  exact ⟨_, _, fun lam hlam => ⟨F.norm_dtnInv_le_of_gap hc hδ hcl hgap hlam,
    F.traceNorm_deriv_R_le_of_gap hδ hgap one_pos hlam hP⟩⟩

/-- Uniform `K` for a closed form with a gap. -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.exists_uniform_K (F : ClosedForm V B H) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) :
    ∃ K : ℝ, ∀ lam (hlam : 0 < lam), ‖(F.toFormData lam hlam).dtnInv‖ ≤ K := by
  obtain ⟨c, hc, hcl⟩ := F.closed
  exact ⟨_, fun lam hlam => F.norm_dtnInv_le_of_gap hc hδ hcl hgap hlam⟩

/-! ### The fibre and capped forms -/

section Forms

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

/-- **The fibre form has a spectral gap** when the fibre has `h⁰ = 0`. -/
theorem fibreForm_exists_gap (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁)
    (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (z : FibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂) :
    ∃ δ, 0 < δ ∧ ∀ u, δ * ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).ι u‖ ^ 2 ≤
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).q u u := by
  obtain ⟨T, hT⟩ := nsFibre_kreinSpectralInputs_uncond B τ S P e₁ e₂ he₁ he₂ hcharts A
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ one_pos
  have i := flatFibreSpinNoHarmonic_of_fibre B τ S hcharts A P e₁ e₂ he₁ he₂ z
  unfold FlatFibreSpinNoHarmonic at i
  exact ⟨T.ℓ 0, T.ℓ_zero_pos (complexFibreIntegratedHeatSpectralControl _ _ _ _) hT, T.gap⟩

/-- **The matched capped form has a spectral gap** when the base has `h⁰ = 0`. -/
theorem cappedForm_exists_gap (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀)
    (h₂ : r₀ < 1 / 4) (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A P) :
    ∃ δ, 0 < δ ∧ ∀ u, δ * ‖(cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).ι u‖ ^ 2 ≤
      (cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).q u u := by
  obtain ⟨T, hT⟩ := matchedCapped_kreinSpectralInputs_uncond B S hcharts A e₁ e₂ he₁ he₂ P L
    h₁ h₂ (spinAnalyticPartition P) one_pos
  have i := matchedCappedBaseSpinNoHarmonic_of_base B S hcharts A e₁ e₂ he₁ he₂ P hbase L
  unfold MatchedCappedBaseSpinNoHarmonic at i
  exact ⟨T.ℓ 0, T.ℓ_zero_pos (complexFibreIntegratedHeatSpectralControl _ _ _ _) hT, T.gap⟩

/-- **Per-`m` constants on the fibre side**: `‖R(λ)⁻¹‖ ≤ K`, `‖R′(λ)‖₁ ≤ M` for all `λ > 0`. -/
theorem fibreForm_uniform_K_M (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁)
    (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
    (z : FibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂) :
    ∃ K M : ℝ, ∀ lam (hlam : 0 < lam),
      ‖((fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).toFormData lam hlam).dtnInv‖ ≤ K ∧
      traceNorm (deriv (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).R lam) ≤ M := by
  obtain ⟨δ, hδ, hgap⟩ := fibreForm_exists_gap B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂ z
  exact ClosedForm.exists_uniform_K_M _ hδ hgap
    (nsTwoCircle_isHilbertSchmidt_P B τ S P e₁ e₂ he₁ he₂ hcharts A _ h₁ h₁₂ h₂ one_pos)

/-- **Per-`m` constant `K` on the capped side.** -/
theorem cappedForm_uniform_K (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀)
    (h₂ : r₀ < 1 / 4) (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A P) :
    ∃ K : ℝ, ∀ lam (hlam : 0 < lam),
      ‖((cappedForm B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂).toFormData lam hlam).dtnInv‖ ≤ K := by
  obtain ⟨δ, hδ, hgap⟩ := cappedForm_exists_gap B S hcharts A P e₁ e₂ he₁ he₂ L h₁ h₂ hbase
  exact ClosedForm.exists_uniform_K _ hδ hgap

end Forms

end ArithCoh.Jorgenson.Gluing.Convergence
