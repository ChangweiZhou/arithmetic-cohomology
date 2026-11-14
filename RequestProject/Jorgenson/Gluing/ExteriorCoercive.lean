module

public import RequestProject.Jorgenson.Gluing.ExteriorCoerciveMode
public import RequestProject.Jorgenson.Gluing.CapCutResidualIso
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsGap
public import RequestProject.Jorgenson.Gluing.GateCleanupZeroModes

/-!
# Exterior coercivity, part 2: `BaseExteriorCoercive` from `h⁰ = 0` of the base

**The argument.** Fix one cap length `L₀` and cut radius `r₀`. The matched capped base form at
`L₀` has a spectral gap `δ > 0` (Krein spectral inputs + `h⁰ = 0`, transported from the base by
`isEmpty_zeroIndex_of_metric`), and, being closed with a bounded trace, satisfies a trace
inequality `‖γ u‖² ≤ C (q(u) + m(u))`. Hence `m(u) + ‖γ u‖² ≤ M q(u)` on the capped form.

For an exterior element `v` with trace `φ`, glue `v` with a cap extension `w` of `φ` (the
splitting `matchedCapSplitting'`): `m°(v) + ‖φ‖² ≤ M (q°(v) + qᵃ(w))`. The cap extension is the
harmonic extension `E(μ) φ` of `qᵃ + μ mᵃ`, with
`qᵃ(w) ≤ ⟪R_cap(μ) φ, φ⟫ ≤ 8 K nsHalfD φ + 2π μ ‖φ‖²` (`inner_capDiskOp₂_le_nsHalfD`: the
holomorphic modes `ν > 0` cost only `O(μ)`), and `μ → 0`.

* `extCoercive_of_split` (abstract);
* **`baseExteriorCoercive_of_noHarmonic`**: `BaseSpinNoHarmonic → BaseExteriorCoercive` (any
  frame partition `Pc`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### Abstract -/

section Abstract

variable {V Vo Va B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Gluing an exterior and a cap element with the same trace. -/
theorem splitGlue {F : KerClosedForm V B} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting F Fo Fa) {v : Vo} {w : Va}
    (h : Fo.γ v = Fa.γ w) : ∃ u, X.ρo u = v ∧ X.ρa u = w := by
  obtain ⟨u₀, hu₀⟩ := F.surj (Fo.γ v)
  obtain ⟨u₁, h₁o, h₁a⟩ := X.glue_out (v - X.ρo u₀) (by rw [map_sub, X.γo, hu₀, sub_self])
  obtain ⟨u₂, h₂o, h₂a⟩ := X.glue_ann (w - X.ρa u₀) (by rw [map_sub, X.γa, hu₀, h, sub_self])
  refine ⟨u₀ + u₁ + u₂, ?_, ?_⟩
  · rw [map_add, map_add, h₁o, h₂o]; abel
  · rw [map_add, map_add, h₁a, h₂a]; abel

/-- **Exterior coercivity from a gap of the glued form** and cap extensions whose energy is
controlled by `K D` up to any `ε > 0`. -/
theorem extCoercive_of_split {F : ClosedForm V B H} {Fo : KerClosedForm Vo B}
    {Fa : KerClosedForm Va B} (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa)
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ u, δ * ‖F.ι u‖ ^ 2 ≤ F.q u u)
    (hqo : ∀ v, 0 ≤ Fo.q v v) {D : B → ℝ} (hD : ∀ φ, 0 ≤ D φ) {K : ℝ}
    (hext : ∀ φ ε, 0 < ε → ∃ w, Fa.γ w = φ ∧ Fa.q w w ≤ K * D φ + ε) :
    ∃ c₀, 0 < c₀ ∧ ExtCoercive Fo D c₀ := by
  obtain ⟨c, hc, hcl⟩ := F.closed
  set Cγ := ‖F.γ‖
  set M := 1 / δ + Cγ ^ 2 / c * (1 + 1 / δ)
  set K' := max 1 K
  have hM : 0 < M := by positivity
  have hK' : 0 < K' := lt_max_of_lt_left one_pos
  -- on the glued form
  have hglued : ∀ u, ‖F.ι u‖ ^ 2 + ‖F.γ u‖ ^ 2 ≤ M * F.q u u := by
    intro u
    have h1 : ‖F.ι u‖ ^ 2 ≤ F.q u u / δ := by rw [le_div_iff₀ hδ]; linarith [hgap u]
    have h2 : ‖F.γ u‖ ^ 2 ≤ Cγ ^ 2 * ‖u‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.γ.le_opNorm u) 2
    have h3 : ‖u‖ ^ 2 ≤ (F.q u u + ‖F.ι u‖ ^ 2) / c := by rw [le_div_iff₀ hc]; linarith [hcl u]
    have hq := F.nonneg u
    have h4 : Cγ ^ 2 * ‖u‖ ^ 2 ≤ Cγ ^ 2 * ((F.q u u + F.q u u / δ) / c) :=
      mul_le_mul_of_nonneg_left (h3.trans (div_le_div_of_nonneg_right (by linarith) hc.le))
        (sq_nonneg _)
    have e : M * F.q u u = F.q u u / δ + Cγ ^ 2 * ((F.q u u + F.q u u / δ) / c) := by
      simp only [M]; field_simp
    linarith
  refine ⟨1 / (M * K'), by positivity, fun v => ?_⟩
  set φ := Fo.γ v
  have hmain : ∀ ε, 0 < ε → Fo.m v v + ‖φ‖ ^ 2 ≤ M * (K' * (Fo.q v v + D φ) + ε) := by
    intro ε hε
    obtain ⟨w, hw, hwq⟩ := hext φ ε hε
    obtain ⟨u, huo, hua⟩ := splitGlue X (v := v) (w := w) hw.symm
    have hq := X.q_split u u
    have hm := X.m_split u u
    have hγ := X.γo u
    rw [huo, hua] at hq hm
    rw [huo] at hγ
    rw [KerClosedForm.ofClosedForm_m_apply, real_inner_self_eq_norm_sq] at hm
    change F.q u u = _ at hq
    change Fo.γ v = F.γ u at hγ
    have hma := Fa.m_nonneg w
    have hg := hglued u
    rw [← hγ] at hg
    have hKD : K * D φ ≤ K' * D φ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hD φ)
    have hqo' : Fo.q v v ≤ K' * Fo.q v v := le_mul_of_one_le_left (hqo v) (le_max_left _ _)
    have : F.q u u ≤ K' * (Fo.q v v + D φ) + ε := by rw [hq]; nlinarith
    nlinarith
  have hle : Fo.m v v + ‖φ‖ ^ 2 ≤ M * (K' * (Fo.q v v + D φ)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := hmain (ε / M) (div_pos hε hM)
    rw [mul_add, mul_div_cancel₀ _ hM.ne'] at this
    exact this
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  linarith

end Abstract

/-! ### The matched capped base -/

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The cap extensions**: every trace `φ` has, for every `ε > 0`, an extension `w` into the cap
pair with `qᵃ(w) ≤ 8 capUnifBound T₀ · nsHalfD φ + ε`. -/
theorem matchedCapPair_ext_nsHalfD (L : ℝ) {r₀ : ℝ} (k : Real.sqrt 2 * capRadius L < r₀)
    (k' : r₀ < 1 / 4) (φ : TwoCircleTraceSpace) (ε : ℝ) (hε : 0 < ε) :
    ∃ w, (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k k' k k' Pc).γ w = φ ∧
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k k' k k' Pc).q w w ≤
        8 * capUnifBound (Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L)) * nsHalfD φ + ε := by
  set F := matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k k' k k' Pc
  set T₀ := Real.log r₀ - Real.log (Real.sqrt 2 * capRadius L)
  have hT₀ : 0 < T₀ := by have := log_sqrt_two_lt k; simp only [T₀]; linarith
  set μ := min 1 (ε / (2 * π * ‖φ‖ ^ 2 + 1))
  have hpos : 0 < 2 * π * ‖φ‖ ^ 2 + 1 := by positivity
  have hμ : 0 < μ := lt_min one_pos (div_pos hε hpos)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  refine ⟨F.E μ φ, F.γ_E hμ φ, ?_⟩
  have h := F.inner_R hμ φ φ
  rw [F.qt_apply] at h
  rw [matchedCapPair_R_eq B S hcharts A e₁ e₂ he₁ he₂ P L k k' k k' Pc hμ] at h
  have hb := inner_capDiskOp₂_le_nsHalfD (capRadius_pos L) hμ hμ1 hT₀ le_rfl le_rfl φ
  have hm := F.m_nonneg (F.E μ φ)
  have hμε : 2 * π * μ * ‖φ‖ ^ 2 ≤ ε := by
    have h1 : μ * (2 * π * ‖φ‖ ^ 2 + 1) ≤ ε := by
      rw [← le_div_iff₀ hpos]; exact min_le_right _ _
    have := sq_nonneg ‖φ‖
    nlinarith
  have : 0 ≤ μ * F.m (F.E μ φ) (F.E μ φ) := mul_nonneg hμ.le hm
  linarith

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`BaseExteriorCoercive` from `h⁰ = 0` of the base** (any frame partition `Pc`). -/
theorem baseExteriorCoercive_of_noHarmonic
    (h : CitedInputs.BaseSpinNoHarmonic S hcharts A P) :
    BaseExteriorCoercive B S hcharts A P e₁ e₂ he₁ he₂ Pc := by
  have hr₀ : (1 / 8 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨L₀, hL₀⟩ := (((GluingAssembly.tendsto_capRadius.const_mul (Real.sqrt 2)).eventually
    (gt_mem_nhds (show Real.sqrt 2 * 0 < 1 / 8 by norm_num))).exists)
  -- the gap of the capped form at `L₀`
  obtain ⟨T, hT⟩ := matchedCapped_kreinSpectralInputs_uncond B S hcharts A e₁ e₂ he₁ he₂ P L₀
    hL₀ hr₀ Pc one_pos
  have i : IsEmpty (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue (spinLineAtlas P) Pc
        (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L₀)
        (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L₀))) :=
    isEmpty_zeroIndex_of_metric _ _ _ _ _ _ h
  have hδ : 0 < T.ℓ 0 := T.ℓ_zero_pos (complexFibreIntegratedHeatSpectralControl _ _ _ _) hT
  obtain ⟨c₀, hc₀, hext⟩ := extCoercive_of_split
    (matchedCapSplitting' B S hcharts A e₁ e₂ he₁ he₂ P L₀ hL₀ hr₀ hL₀ hr₀ Pc) hδ T.gap
    (matchedCapOutside_q_nonneg B S hcharts A P e₁ e₂ he₁ he₂ Pc L₀ hL₀ hr₀ hL₀ hr₀)
    nsHalfD_nonneg
    (matchedCapPair_ext_nsHalfD B S hcharts A P e₁ e₂ he₁ he₂ Pc L₀ hL₀ hr₀)
  exact ⟨1 / 8, L₀, hr₀, hL₀, c₀, hc₀, hext⟩

end Capped

end ArithCoh.Jorgenson.Gluing.ExteriorGap
