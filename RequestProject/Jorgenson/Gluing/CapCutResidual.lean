module

public import RequestProject.Jorgenson.Gluing.ExteriorGapCapped
public import RequestProject.Jorgenson.Gluing.CappedInputsDtN

/-!
# The capped cut residual, part 1: `capD` and `extension` (T6, (i), R2)

Two of the three fields of `CapCutResidual … D c₀ K` (`ExteriorGapCapped.lean`) are discharged
for **every** cap length `L` and cut radii, with **one** boundary energy `D` and an `L`-uniform `K`.

**The boundary energy.** `nsHalfD φ = ⟪nsHalfOp φ, φ⟫`, the diagonal mode multiplier
`nsHalfOp = 2π · diag(nsHalfEntry, nsHalfEntry)`,
`nsHalfEntry n = ⅛ (|ν| − ν)/w_ν` (`ν = n + ½`, `w = traceWeight`): one half of the `∂̄`-DtN energy
`¼(κ_ν − ν)|g_ν|² = ¼(|ν| − ν)|g_ν|²` of the **semi-infinite** NS cylinder, in the trace coordinates
`φ_ν = √w_ν g_ν`. It vanishes on the modes `ν > 0` (which extend holomorphically into the
cylinder) and is `≥ ⅛ ‖P₋ φ‖²`-like on the modes `ν < 0`.

* `cutDtN_ge_nu`: `ν ≤ cutDtN n` for the constructed cap mode solutions (the mode energy
  `¼(cutDtN − ν) u(S)²` of the cap disk is a limit of nonnegative integrals,
  `capModeSolutions_energy_tendsto`);
* `cutDtN_nonneg`: `0 ≤ cutDtN n` for `μ > 0` (`cutDtN = κ(1 − r)/(1 + r)`, `|r| ≤ 1`);
* `nsHalfEntry_le_capDiskEntry`: hence `nsHalfEntry n ≤ capDiskEntry cutDtN n` for every mode;
* **`matchedCapPair_capD`** (field `capD`): `nsHalfD (γ w) ≤ qᵃ(w)` on the cap pair of the matched
  capped base, for every `L` and cut radii (Dirichlet principle `inner_R_le` at every `μ > 0`,
  the identification `matchedCapPair_R_eq`, then `μ → 0`);
* `abs_capDiskEntry_le_of`: the explicit entry bound
  `|capDiskEntry cutDtN n| ≤ capEntryBound μ T₀` once the flat-cylinder length is `≥ T₀ > 0`;
* **`matchedCapPair_extension`** (field `extension`): `S φ = E(1) φ` (the harmonic extension of
  `q + m`), `qᵃ(Sφ) + mᵃ(Sφ) = ⟪R(1) φ, φ⟫ ≤ 2π capEntryBound 1 T₀ ‖φ‖²`, uniform as long as both
  cut circles lie at flat-cylinder length `≥ T₀` from the cap.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Manifold ContDiff Topology
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

/-! ### The boundary energy: half the semi-infinite NS cylinder DtN -/

/-- **One half of the semi-infinite NS cylinder `∂̄`-DtN entry** in the trace coordinates:
`⅛ (|ν| − ν)/w_ν`, `ν = n + ½`. -/
def nsHalfEntry (n : ℤ) : ℝ :=
  1 / 8 * (|(n : ℝ) + 1 / 2| - ((n : ℝ) + 1 / 2)) / traceWeight ((n : ℝ) + 1 / 2)

theorem nsHalfEntry_nonneg (n : ℤ) : 0 ≤ nsHalfEntry n := by
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  have := le_abs_self ((n : ℝ) + 1 / 2)
  unfold nsHalfEntry
  apply div_nonneg _ hw.le
  nlinarith

theorem abs_nsHalfEntry_le (n : ℤ) : |nsHalfEntry n| ≤ 1 / 4 := by
  rw [abs_of_nonneg (nsHalfEntry_nonneg n)]
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hwν : |(n : ℝ) + 1 / 2| ≤ traceWeight ((n : ℝ) + 1 / 2) := le_max_right _ _
  have := neg_abs_le ((n : ℝ) + 1 / 2)
  unfold nsHalfEntry
  rw [div_le_iff₀ hw]
  nlinarith

/-- The boundary operator `2π · diag(nsHalfEntry, nsHalfEntry)`. -/
def nsHalfOp : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  (2 * π) • modeBlockOp (diagBlock nsHalfEntry nsHalfEntry)

/-- **The boundary energy `D`**: one half of the semi-infinite NS cylinder DtN energy at both cut
circles. -/
def nsHalfD (φ : TwoCircleTraceSpace) : ℝ := ⟪nsHalfOp φ, φ⟫_ℝ

theorem nsHalfD_eq (φ : TwoCircleTraceSpace) :
    nsHalfD φ = 2 * π *
      (⟪Realify.map (lpMul nsHalfEntry) φ.fst, φ.fst⟫_ℝ +
        ⟪Realify.map (lpMul nsHalfEntry) φ.snd, φ.snd⟫_ℝ) := by
  rw [nsHalfD, nsHalfOp, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    WithLp.prod_inner_apply]
  rw [← modeBlockOp_diag_fst, ← modeBlockOp_diag_snd]
  rfl

theorem nsHalfD_nonneg (φ : TwoCircleTraceSpace) : 0 ≤ nsHalfD φ := by
  rw [nsHalfD_eq]
  have h1 := (hasSum_inner_map_lpMul abs_nsHalfEntry_le φ.fst).nonneg
    fun n => mul_nonneg (nsHalfEntry_nonneg n) (sq_nonneg _)
  have h2 := (hasSum_inner_map_lpMul abs_nsHalfEntry_le φ.snd).nonneg
    fun n => mul_nonneg (nsHalfEntry_nonneg n) (sq_nonneg _)
  positivity

/-! ### Signs of the cut-circle DtN -/

section Signs

variable {L μ r : ℝ}

theorem capModeEnergyDensity_nonneg {ν μ : ℝ} (hμ : 0 ≤ μ) (p u u' : ℝ → ℝ) (s : ℝ) :
    0 ≤ capModeEnergyDensity ν μ p u u' s := by
  unfold capModeEnergyDensity
  have := Real.exp_pos (-p s)
  have := Real.exp_pos (p s)
  positivity

/-- **`ν ≤ cutDtN`**: the mode energy of the cap disk is nonnegative. -/
theorem cutDtN_ge_nu (hμ : 0 ≤ μ) (hr : Real.sqrt 2 * capRadius L < r) (n : ℤ) :
    (n : ℝ) + 1 / 2 ≤ (capModeSolutions (capRadius_pos L) hμ (Real.log r)).cutDtN n := by
  set C := capModeSolutions (capRadius_pos L) hμ (Real.log r)
  have ht := capModeSolutions_energy_tendsto (capRadius_pos L) hμ (capTau_log_ge hr) n
  have h0 : 0 ≤ 1 / 4 * (C.cutDtN n - ((n : ℝ) + 1 / 2)) * C.u n (Real.log r) ^ 2 := by
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_le_atBot (Real.log r)] with a ha
    exact intervalIntegral.integral_nonneg ha fun s _ => capModeEnergyDensity_nonneg hμ _ _ _ s
  have hu : 0 < C.u n (Real.log r) ^ 2 := by
    have := C.hS n
    positivity
  have h1 : 0 ≤ 1 / 4 * (C.cutDtN n - ((n : ℝ) + 1 / 2)) := nonneg_of_mul_nonneg_left h0 hu
  linarith

/-- **`0 ≤ cutDtN`** for `μ > 0`: `cutDtN = κ(1 − r)/(1 + r)` with `|r| ≤ 1`. -/
theorem cutDtN_nonneg (hμ : 0 < μ) (hr : Real.sqrt 2 * capRadius L < r) (n : ℤ) :
    0 ≤ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r)).cutDtN n := by
  set C := capModeSolutions (capRadius_pos L) hμ.le (Real.log r)
  have hS := (log_sqrt_two_lt hr).le
  rw [C.cutDtN_eq (capRadius_pos L) hμ hS n, capCutDtN, capDtN]
  set κ := collarKappa ((n : ℝ) + 1 / 2) μ
  set T := Real.log r - Real.log (Real.sqrt 2 * capRadius L)
  have hκ : 0 < κ := collarKappa_pos _ hμ
  have hT : 0 ≤ T := by simp only [T]; linarith
  have hb := C.robin_nonneg (capRadius_pos L) hμ.le hS n
  have hr' := abs_capReflection_le (T := T) hκ hb
  have he : Real.exp (-2 * κ * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h := abs_le.1 (hr'.trans he)
  apply div_nonneg (mul_nonneg hκ.le (by linarith)) (by linarith)

/-- **The entry comparison**: `nsHalfEntry n ≤ capDiskEntry cutDtN n`. -/
theorem nsHalfEntry_le_capDiskEntry (hμ : 0 < μ) (hr : Real.sqrt 2 * capRadius L < r) (n : ℤ) :
    nsHalfEntry n ≤
      capDiskEntry (capModeSolutions (capRadius_pos L) hμ.le (Real.log r)).cutDtN n := by
  have h1 := cutDtN_ge_nu (L := L) hμ.le hr n
  have h2 := cutDtN_nonneg (L := L) hμ hr n
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  unfold nsHalfEntry capDiskEntry
  apply div_le_div_of_nonneg_right _ hw.le
  rcases le_or_gt 0 ((n : ℝ) + 1 / 2) with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

end Signs

/-! ### `capD` -/

/-- The mode sums of two diagonal multipliers compare entrywise. -/
theorem inner_map_lpMul_le {d e : ℤ → ℝ} {K₁ K₂ : ℝ} (hd : ∀ n, |d n| ≤ K₁)
    (he : ∀ n, |e n| ≤ K₂) (hde : ∀ n, d n ≤ e n) (x : CircleTraceSpace) :
    ⟪Realify.map (lpMul d) x, x⟫_ℝ ≤ ⟪Realify.map (lpMul e) x, x⟫_ℝ :=
  hasSum_le (fun n => mul_le_mul_of_nonneg_right (hde n) (sq_nonneg _))
    (hasSum_inner_map_lpMul hd x) (hasSum_inner_map_lpMul he x)

/-- **`D ≤ ⟪R_cap(μ) φ, φ⟫`** for the cap-disk operator of the matched cap pair. -/
theorem nsHalfD_le_capDiskOp₂ {L μ r₁ r₂ : ℝ} (hμ : 0 < μ) (h₁ : Real.sqrt 2 * capRadius L < r₁)
    (h₂ : Real.sqrt 2 * capRadius L < r₂) (φ : TwoCircleTraceSpace) :
    nsHalfD φ ≤ ⟪capDiskOp₂ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
        (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂)) φ, φ⟫_ℝ := by
  obtain ⟨K₁, hK₁⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₁)
    (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
  obtain ⟨K₂, hK₂⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₂)
    (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂))
  rw [nsHalfD_eq, inner_capDiskOp₂]
  have a1 := inner_map_lpMul_le abs_nsHalfEntry_le hK₁
    (nsHalfEntry_le_capDiskEntry (L := L) hμ h₁) φ.fst
  have a2 := inner_map_lpMul_le abs_nsHalfEntry_le hK₂
    (nsHalfEntry_le_capDiskEntry (L := L) hμ h₂) φ.snd
  have hpi : 0 < 2 * π := by positivity
  nlinarith

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

/-- **The field `capD`**: `nsHalfD (γ w) ≤ qᵃ(w)` on the cap pair of the matched capped base, for
every cap length and cut radii. -/
theorem matchedCapPair_capD (w) :
    nsHalfD ((matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ w) ≤
      (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q w w := by
  set F := matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc
  have key : ∀ μ, 0 < μ → nsHalfD (F.γ w) ≤ F.q w w + μ * F.m w w := by
    intro μ hμ
    have h1 := nsHalfD_le_capDiskOp₂ (L := L) hμ k₁ k₂ (F.γ w)
    rw [← matchedCapPair_R_eq B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc hμ] at h1
    have h2 := F.inner_R_le hμ (F.γ w) (w := w) rfl
    rw [F.qt_apply] at h2
    exact h1.trans h2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hm := F.m_nonneg w
  have hμ : 0 < ε / (F.m w w + 1) := div_pos hε (by linarith)
  have h := key _ hμ
  have hle : ε / (F.m w w + 1) * F.m w w ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end Capped

/-! ### `extension` -/

/-- The explicit bound of the cap disk entries at flat-cylinder length `≥ T₀`. -/
def capEntryBound (μ T₀ : ℝ) : ℝ :=
  1 / 4 * (2 * (1 + Real.sqrt (4 * μ)) / (1 - Real.exp (-2 * Real.sqrt (4 * μ) * T₀)) + 1)

/-- **The entries of the cap disk DtN are bounded uniformly in the flat-cylinder length `≥ T₀`.** -/
theorem abs_capDiskEntry_le_of {δ μ S T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hT₀ : 0 < T₀)
    (hS : T₀ ≤ S - Real.log (Real.sqrt 2 * δ)) (C : CapModeSolutions δ μ S) (n : ℤ) :
    |capDiskEntry C.cutDtN n| ≤ capEntryBound μ T₀ := by
  have hS' : Real.log (Real.sqrt 2 * δ) < S := by linarith
  set T := S - Real.log (Real.sqrt 2 * δ)
  set q₀ := Real.exp (-2 * Real.sqrt (4 * μ) * T₀)
  have hs4 : 0 < Real.sqrt (4 * μ) := Real.sqrt_pos.2 (by linarith)
  have hq₀ : q₀ < 1 := by
    simp only [q₀]; rw [Real.exp_lt_one_iff]; nlinarith
  have hq₀0 : 0 < 1 - q₀ := by linarith
  unfold capEntryBound
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκs : Real.sqrt (4 * μ) ≤ κ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])
  have hκu : κ ≤ |ν| + Real.sqrt (4 * μ) := collarKappa_le_abs_add ν hμ.le
  have hb := C.robin_nonneg hδ hμ.le hS'.le n
  have hβ : C.cutDtN n = capDtN κ T (C.robin n) := by
    rw [C.cutDtN_eq hδ hμ hS'.le n]; rfl
  set rr := capReflection κ T (C.robin n)
  have hr : |rr| ≤ q₀ := (abs_capReflection_le hκ hb).trans
    (Real.exp_le_exp.mpr (by nlinarith))
  have h1r : 1 - q₀ ≤ 1 + rr := by linarith [neg_abs_le rr]
  have hβb : |C.cutDtN n| ≤ 2 * κ / (1 - q₀) := by
    have h2 : |1 - rr| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (hr.trans hq₀.le)]
    have h3 : |1 - rr| * (1 - q₀) ≤ 2 * (1 + rr) :=
      mul_le_mul h2 h1r (by linarith) (by norm_num)
    have e : C.cutDtN n = κ * (1 - rr) / (1 + rr) := hβ
    rw [e, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (by linarith : 0 < 1 + rr),
      div_le_div_iff₀ (by linarith) hq₀0]
    nlinarith [abs_nonneg (1 - rr)]
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hw := traceWeight_pos ν
  rw [capDiskEntry, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_le_iff₀ hw]
  have hsub : |C.cutDtN n - ν| ≤ 2 * κ / (1 - q₀) + |ν| := (abs_sub _ _).trans (by linarith)
  have hk2 : 2 * κ / (1 - q₀) ≤ 2 * (1 + Real.sqrt (4 * μ)) / (1 - q₀) * traceWeight ν := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq₀0]
    nlinarith
  nlinarith

theorem capEntryBound_nonneg {μ T₀ : ℝ} (hμ : 0 < μ) (hT₀ : 0 < T₀) : 0 ≤ capEntryBound μ T₀ := by
  have hs4 : 0 < Real.sqrt (4 * μ) := Real.sqrt_pos.2 (by linarith)
  have hq : Real.exp (-2 * Real.sqrt (4 * μ) * T₀) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have : 0 < 1 - Real.exp (-2 * Real.sqrt (4 * μ) * T₀) := by linarith
  unfold capEntryBound
  positivity

theorem inner_map_lpMul_le_norm {d : ℤ → ℝ} {K : ℝ} (hd : ∀ n, |d n| ≤ K)
    (x : CircleTraceSpace) : ⟪Realify.map (lpMul d) x, x⟫_ℝ ≤ K * ‖x‖ ^ 2 := by
  have h0 : ‖Realify.map (lpMul d)‖ ≤ ‖lpMul d‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
      (lpMul d).le_opNorm (Realify.down (X := L2Z) x)
  have h1 : ‖Realify.map (lpMul d)‖ ≤ K := h0.trans (norm_lpMul_le hd)
  calc ⟪Realify.map (lpMul d) x, x⟫_ℝ ≤ ‖Realify.map (lpMul d) x‖ * ‖x‖ := real_inner_le_norm _ _
    _ ≤ ‖Realify.map (lpMul d)‖ * ‖x‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((Realify.map (lpMul d)).le_opNorm x) (norm_nonneg _)
    _ ≤ K * ‖x‖ * ‖x‖ := by gcongr
    _ = K * ‖x‖ ^ 2 := by ring

/-- **The quadratic form of the cap disk operator is bounded uniformly in the flat-cylinder
lengths `≥ T₀`.** -/
theorem inner_capDiskOp₂_le {δ μ S₁ S₂ T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hT₀ : 0 < T₀)
    (hS₁ : T₀ ≤ S₁ - Real.log (Real.sqrt 2 * δ)) (hS₂ : T₀ ≤ S₂ - Real.log (Real.sqrt 2 * δ))
    (C₁ : CapModeSolutions δ μ S₁) (C₂ : CapModeSolutions δ μ S₂) (φ : TwoCircleTraceSpace) :
    ⟪capDiskOp₂ C₁ C₂ φ, φ⟫_ℝ ≤ 2 * π * capEntryBound μ T₀ * ‖φ‖ ^ 2 := by
  rw [inner_capDiskOp₂, WithLp.prod_norm_sq_eq_of_L2]
  have a1 := inner_map_lpMul_le_norm (abs_capDiskEntry_le_of hδ hμ hT₀ hS₁ C₁) φ.fst
  have a2 := inner_map_lpMul_le_norm (abs_capDiskEntry_le_of hδ hμ hT₀ hS₂ C₂) φ.snd
  have hpi : 0 < 2 * π := by positivity
  nlinarith

section CappedExt

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (P : SpinAtlas S) (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

/-- **The field `extension`**: the harmonic extension `E(1)` of `q + m` into the cap pair, with
`qᵃ + mᵃ ≤ 2π capEntryBound 1 T₀ ‖φ‖²` as soon as both cut circles lie at flat-cylinder length
`≥ T₀ > 0` from the cap. -/
theorem matchedCapPair_extension {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hT₁ : T₀ ≤ Real.log r₁ - Real.log (Real.sqrt 2 * capRadius L))
    (hT₂ : T₀ ≤ Real.log r₂ - Real.log (Real.sqrt 2 * capRadius L)) :
    ∃ Sx : TwoCircleTraceSpace → matchedCapV L (pos_of_matched L k₁) (pos_of_matched L k₂),
      (∀ φ, (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).γ (Sx φ) = φ) ∧
      ∀ φ, (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).q (Sx φ) (Sx φ) +
        (matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc).m (Sx φ) (Sx φ) ≤
          2 * π * capEntryBound 1 T₀ * ‖φ‖ ^ 2 := by
  set F := matchedCapPair B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc
  refine ⟨fun φ => F.E 1 φ, fun φ => F.γ_E one_pos φ, fun φ => ?_⟩
  have h := F.inner_R one_pos φ φ
  rw [F.qt_apply, one_mul] at h
  rw [← h, matchedCapPair_R_eq B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂' Pc one_pos]
  exact inner_capDiskOp₂_le (capRadius_pos L) one_pos hT₀ hT₁ hT₂ _ _ φ

end CappedExt

end ArithCoh.Jorgenson.Gluing.ExteriorGap
