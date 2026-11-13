module

public import RequestProject.Jorgenson.Gluing.ExteriorCoercive
public import RequestProject.Jorgenson.ForwardJorgensonThetaBridge

/-!
# Fibre `h⁰ = 0` from base `h⁰ = 0` (the uniform spin gap of the fibres)

The converse of `KreinSpectralInputs.ℓ_zero_pos` / `fibreForm_exists_gap`: a spectral gap of the
NS two-circle form of a flat-neck fibre forces `h⁰ = 0` on that fibre. Combined with the uniform
fibre gap `fibreForm_uniformGap` (whose residual `BaseExteriorCoercive` is proved from base
`h⁰ = 0` by `baseExteriorCoercive_of_noHarmonic`), every fibre at a small enough plumbing
parameter has no harmonic spinor. This uses only the base `h⁰ = 0` (no theta function, no
fibre marking, no `SpinThetaVanishing`).

* `KreinSpectralInputs.ℓ_zero_pos_of_gap`: a gap `δ > 0` of the closed form gives `ℓ₀ > 0`;
* `KreinSpectralInputs.isEmpty_zeroIndex_of_ℓ_zero_pos`: `ℓ₀ > 0` and `θ_F = 2 θ_e` give no zero
  modes of `e`;
* **`fibreSpinNoHarmonic_of_gap`**: a gap of `fibreForm … τ` gives `FibreSpinNoHarmonic … τ`;
* **`eventually_fibre_h0_eq_zero`**: base `h⁰ = 0` and `τ_m → 0` give, eventually in `m`,
  `(spinCocycle (plumbingSpinAtlas B (τ m) S P …)).h0 = 0`;
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.ThetaBridge

/-! ### Abstract: a gap of the closed form excludes zero modes -/

section Abstract

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **A gap of the form gives `ℓ₀ > 0`.** If `ℓ₀ = 0`, the eigenvector `b₀` of the resolvent
`G(s) b₀ = s⁻¹ b₀` is `ι w` with `q(w, w) = 0` and `ι w ≠ 0`. -/
theorem KreinSpectralInputs.ℓ_zero_pos_of_gap {F : ClosedForm V B H} {s : ℝ} {hs : 0 < s}
    (S : KreinSpectralInputs F s hs) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u) : 0 < S.ℓ 0 := by
  by_contra hneg
  have h0 : S.ℓ 0 = 0 := le_antisymm (not_lt.1 hneg) (S.hℓ0 0)
  set D := F.toFormData s hs
  set x := S.b 0
  have hx : ‖x‖ = 1 := S.b.orthonormal.1 0
  set w := D.sol x
  have hGw : D.resolvent x = D.ι w := D.resolvent_spec x (D.a_sol x)
  have hι : D.ι = F.ι := rfl
  have hιw : F.ι w = s⁻¹ • x := by
    rw [← hι, ← hGw, S.hG 0, h0, add_zero]
  have haww : D.a w w = s⁻¹ := by
    rw [D.a_sol, hι, hιw, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have haww' : D.a w w = F.q w w + s * ‖F.ι w‖ ^ 2 := by
    change F.qt s w w = _
    rw [F.qt_apply, real_inner_self_eq_norm_sq]
  have hnorm : ‖F.ι w‖ = s⁻¹ := by
    rw [hιw, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
  have hss : s * s⁻¹ ^ 2 = s⁻¹ := by field_simp
  have hq : F.q w w = 0 := by
    rw [haww, hnorm, hss] at haww'
    linarith
  have hg := hgap w
  rw [hq, hnorm] at hg
  have : 0 < δ * s⁻¹ ^ 2 := by positivity
  linarith

/-- **`ℓ₀ > 0` excludes zero modes** of an eigenvalue list `e` whose heat trace is half the
closed-form heat trace. -/
theorem KreinSpectralInputs.isEmpty_zeroIndex_of_ℓ_zero_pos {F : ClosedForm V B H} {s : ℝ}
    {hs : 0 < s} (S : KreinSpectralInputs F s hs) {ι : Type*} {e : ι → ℝ} (C : SpectralControl e)
    (h : ∀ t, 0 < t → spectralTrace S.ℓ t = 2 * spectralTrace e t) (hℓ : 0 < S.ℓ 0) :
    IsEmpty (ZeroIndex e) := by
  refine ⟨fun ⟨i, hi⟩ => ?_⟩
  have hpos : ∀ j, 0 < S.ℓ j := fun j => lt_of_lt_of_le hℓ (S.hℓ (Nat.zero_le j))
  have hT := spectralTrace_tendsto_zero hpos (S.hθ 1 one_pos)
  have hge : ∀ t, 0 < t → 2 ≤ spectralTrace S.ℓ t := by
    intro t ht
    rw [h t ht]
    have := (C.heat_summable t ht).le_tsum i (fun j _ => (Real.exp_pos _).le)
    rw [hi, mul_zero, Real.exp_zero] at this
    change 1 ≤ spectralTrace e t at this
    linarith
  have hev : ∀ᶠ t in atTop, spectralTrace S.ℓ t < 1 := hT.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨t, ht1, ht2⟩ := (hev.and (eventually_gt_atTop 0)).exists
  have := hge t ht2
  linarith

end Abstract

/-! ### The fibres -/

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)

set_option maxHeartbeats 1000000 in
/-- **A gap of the fibre form gives `h⁰ = 0` on the fibre** (`FibreSpinNoHarmonic`). -/
theorem fibreSpinNoHarmonic_of_gap (τ : Parameter) {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁)
    (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u, δ * ‖(fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).ι u‖ ^ 2 ≤
      (fibreForm B S hcharts A P e₁ e₂ he₁ he₂ τ h₁ h₁₂ h₂).q u u) :
    FibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂ := by
  obtain ⟨T, hT⟩ := nsFibre_kreinSpectralInputs_uncond B τ S P e₁ e₂ he₁ he₂ hcharts A
    (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ one_pos
  have i : FlatFibreSpinNoHarmonic B τ S hcharts A P e₁ e₂ he₁ he₂ :=
    KreinSpectralInputs.isEmpty_zeroIndex_of_ℓ_zero_pos T
      (complexFibreIntegratedHeatSpectralControl _ _ _ _) hT
      (KreinSpectralInputs.ℓ_zero_pos_of_gap T hδ hgap)
  exact isEmpty_zeroIndex_of_metric _ _ _ _ _ _ i

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Fibre `h⁰ = 0` from base `h⁰ = 0`**: along any plumbing parameters `τ_m → 0`, eventually
the fibre spin cocycle has no holomorphic section. -/
theorem eventually_fibre_h0_eq_zero (hbase : CitedInputs.BaseSpinNoHarmonic S hcharts A P)
    (τ : ℕ → Parameter) (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) :
    ∀ᶠ m in atTop,
      (spinCocycle (plumbingSpinAtlas B (τ m) S P e₁ e₂ he₁ he₂ hcharts)).h0 = 0 := by
  have hX := ExteriorGap.baseExteriorCoercive_of_noHarmonic B S hcharts A P e₁ e₂ he₁ he₂
    (spinAnalyticPartition P) hbase
  obtain ⟨δ, hδ, Γ, ρ, hρ, hU⟩ := ExteriorGap.fibreForm_uniformGap B S hcharts A P e₁ e₂ he₁ he₂
    (spinAnalyticPartition P) (ρ₁ := 1 / 8) (ρ₂ := 1 / 5) (by norm_num) (by norm_num)
    (by norm_num) hX
  have hτn : Tendsto (fun m => ‖(τ m).value‖) atTop (𝓝 0) := by
    simpa using hτ.norm
  filter_upwards [hτn.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num)),
    hτn.eventually (gt_mem_nhds hρ)] with m hm1 hm2
  have h₁ : 4 * ‖(τ m).value‖ < 1 / 8 := by linarith
  have h8 : 8 * ‖(τ m).value‖ ≤ 1 / 8 := by linarith
  have hF := fibreSpinNoHarmonic_of_gap B S hcharts A P e₁ e₂ he₁ he₂ (τ m) h₁
    (show (1 / 8 : ℝ) < 1 / 5 by norm_num) (show (1 / 5 : ℝ) < 1 / 4 by norm_num) hδ
    (hU (τ m) h₁ h8 hm2).gap
  exact (isEmpty_zeroIndex_iff_h0_eq_zero _ _ _ _).mp hF

end Fibre

end ArithCoh.Jorgenson.ThetaC5
