module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0

/-!
# The new B-loop `bNew` of the Tate fibre (real positive parameter)

Fix `1/4 < r < 1` and a parameter `τ` with `τ.value = s ∈ ℝ`, `s > 0` (the member-0 parameters
`pairZeroN₀.parameter m` are `1/(m + c + 1)`). Codex's crossing chain `p1CrossingArc r`
(exterior radial segment `z = 2/r → r/2` in `chartN`, then the logarithmic neck segment
`z₁ = r → s/r`) is closed but not C¹: the speeds at the two junctions do not match. We
reparametrize the **neck segment** by the cubic Hermite polynomial `herm b₀ b₁` (`0 ↦ 0`,
`1 ↦ 1`, end slopes `b₀`, `b₁`), with the slopes forced by the two junction conditions
`2 v₀ = r L b₀` and `(2/s)(s/r) L b₁ = v₀` (`v₀ = r/2 − 2/r`, `L = log s − 2 log r`).

* `herm`, `herm'`, `herm_hasDerivAt`, `herm'_pos` (for `0 < b₀, b₁`, `b₀ + b₁ ≤ 3`),
  `herm_strictMonoOn`, `herm_mem`;
* `bNewChain τ … : ChartChain (tFib τ) 1`: the exterior radial segment, then
  `neckCrossing τ r ∘ herm b₀ b₁`;
* **`bNewLoop τ s hs hs0 r hr hr1 hb : EmbeddedLoop (tFib τ)`** (regularity, both C¹
  junctions, injectivity via the Tate map `tateMap`);
* **`bNewLoop_integral`**: its period of *every* differential equals that of Codex's crossing
  chain `(p1CrossingArc r).chartChain` (change of variables on the neck segment). Hence
  `bNewLoop_crossingPeriods`: the `crossing_periods` field of `FibreMarkingInput`.
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1

/-! ### The cubic Hermite reparametrization -/

section Herm

variable (a c : ℝ)

/-- The cubic Hermite polynomial with `h 0 = 0`, `h 1 = 1`, `h' 0 = a`, `h' 1 = c`. -/
def herm (t : ℝ) : ℝ :=
  3 * t ^ 2 - 2 * t ^ 3 + a * (t - 2 * t ^ 2 + t ^ 3) + c * (t ^ 3 - t ^ 2)

/-- Its derivative, `(6 − 2a − 2c) t(1−t) + a(1−t)² + c t²`. -/
def herm' (t : ℝ) : ℝ := (6 - 2 * a - 2 * c) * (t * (1 - t)) + a * (1 - t) ^ 2 + c * t ^ 2

theorem herm_hasDerivAt (t : ℝ) : HasDerivAt (herm a c) (herm' a c t) t := by
  have h : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 2 * t ^ 3 + a * (t - 2 * t ^ 2 + t ^ 3) +
      c * (t ^ 3 - t ^ 2))
      (3 * (2 * t) - 2 * (3 * t ^ 2) + a * (1 - 2 * (2 * t) + 3 * t ^ 2) +
        c * (3 * t ^ 2 - 2 * t)) t := by
    have h1 := hasDerivAt_pow 2 t
    have h2 := hasDerivAt_pow 3 t
    have hid := hasDerivAt_id t
    simp only [Nat.cast_ofNat] at h1 h2
    have := (((h1.const_mul 3).sub (h2.const_mul 2)).add
      (((hid.sub (h1.const_mul 2)).add h2).const_mul a)).add ((h2.sub h1).const_mul c)
    convert this using 1
    ring
  convert h using 1
  unfold herm'
  ring

theorem herm_deriv (t : ℝ) : deriv (herm a c) t = herm' a c t := (herm_hasDerivAt a c t).deriv

theorem herm_contDiff : ContDiff ℝ 1 (herm a c) := by
  unfold herm
  fun_prop

theorem herm_continuous : Continuous (herm a c) := (herm_contDiff a c).continuous

@[simp] theorem herm_zero : herm a c 0 = 0 := by simp [herm]
@[simp] theorem herm_one : herm a c 1 = 1 := by simp [herm]; ring
@[simp] theorem herm'_zero : herm' a c 0 = a := by simp [herm']
@[simp] theorem herm'_one : herm' a c 1 = c := by simp [herm']

variable {a c}

theorem herm'_pos (ha : 0 < a) (hc : 0 < c) (hac : a + c ≤ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < herm' a c t := by
  obtain ⟨h0, h1⟩ := ht
  have hA : 0 ≤ (6 - 2 * a - 2 * c) * (t * (1 - t)) :=
    mul_nonneg (by linarith) (mul_nonneg h0 (by linarith))
  have hB : 0 < a * (1 - t) ^ 2 + c * t ^ 2 := by
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simp; exact ha
    · have : 0 < c * t ^ 2 := mul_pos hc (pow_pos h 2)
      have : 0 ≤ a * (1 - t) ^ 2 := mul_nonneg ha.le (sq_nonneg _)
      linarith
  unfold herm'
  linarith

theorem herm_strictMonoOn (ha : 0 < a) (hc : 0 < c) (hac : a + c ≤ 3) :
    StrictMonoOn (herm a c) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (herm_continuous a c).continuousOn
  intro t ht
  rw [interior_Icc] at ht
  rw [herm_deriv]
  exact herm'_pos ha hc hac (Ioo_subset_Icc_self ht)

theorem herm_mem (ha : 0 < a) (hc : 0 < c) (hac : a + c ≤ 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    herm a c t ∈ Icc (0 : ℝ) 1 := by
  have hm := (herm_strictMonoOn ha hc hac).monotoneOn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  constructor
  · simpa using hm h0 ht ht.1
  · simpa using hm ht h1 ht.2

theorem herm_lt_one (ha : 0 < a) (hc : 0 < c) (hac : a + c ≤ 3) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) : herm a c t < 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  simpa using (herm_strictMonoOn ha hc hac) (Ico_subset_Icc_self ht) h1 ht.2

end Herm

/-! ### Real parameters -/

section Real

variable (s r : ℝ)

/-- `L = log s − 2 log r`, the (real) crossing logarithm. -/
def nL : ℝ := Real.log s - 2 * Real.log r

/-- The exterior velocity `v₀ = r/2 − 2/r`. -/
def v0 : ℝ := r / 2 - 2 / r

/-- The first Hermite slope `b₀ = 2 v₀ / (r L)`. -/
def b0 : ℝ := 2 * v0 r / (r * nL s r)

/-- The second Hermite slope `b₁ = r v₀ / (2 L)`. -/
def b1 : ℝ := r * v0 r / (2 * nL s r)

variable {s r}

theorem v0_neg (hr : 1 / 4 < r) (hr1 : r < 1) : v0 r < 0 := by
  have hr0 : 0 < r := by linarith
  unfold v0
  have : r / 2 < 2 / r := by rw [div_lt_div_iff₀ (by norm_num) hr0]; nlinarith
  linarith

theorem nL_neg (hs0 : 0 < s) (hsr : s < r ^ 2) : nL s r < 0 := by
  unfold nL
  have h := Real.log_lt_log hs0 hsr
  rw [Real.log_pow] at h
  push_cast at h
  linarith

theorem b0_pos (hs0 : 0 < s) (hsr : s < r ^ 2) (hr : 1 / 4 < r) (hr1 : r < 1) : 0 < b0 s r := by
  have hr0 : 0 < r := by linarith
  unfold b0
  exact div_pos_of_neg_of_neg (by linarith [v0_neg hr hr1]) (mul_neg_of_pos_of_neg hr0
    (nL_neg hs0 hsr))

theorem b1_pos (hs0 : 0 < s) (hsr : s < r ^ 2) (hr : 1 / 4 < r) (hr1 : r < 1) : 0 < b1 s r := by
  have hr0 : 0 < r := by linarith
  unfold b1
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hr0 (v0_neg hr hr1))
    (by linarith [nL_neg hs0 hsr])

end Real

/-! ### Reparametrization invariance of periods -/

theorem period_comp_reparam {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M}
    (ω : Differential S ℂ) (i : S.ι) (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ)
    (hmem : MapsTo γ (Icc (0 : ℝ) 1) (S.chart i).target)
    (ψ ψ' : ℝ → ℝ) (hψ : ∀ t, HasDerivAt ψ (ψ' t) t) (hψ' : Continuous ψ')
    (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (hmap : MapsTo ψ (Icc 0 1) (Icc 0 1)) :
    period ω i (γ ∘ ψ) = period ω i γ := by
  have hγd : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    ((hγ.differentiable (by norm_num)) x).hasDerivAt
  have hd : ∀ t, deriv (γ ∘ ψ) t = ψ' t • deriv γ (ψ t) := fun t =>
    ((hγd (ψ t)).scomp t (hψ t)).deriv
  unfold period
  set G : ℝ → ℂ := fun x => deriv γ x • coefficient ω i (γ x)
  have hint : (fun t => deriv (γ ∘ ψ) t • coefficient ω i ((γ ∘ ψ) t)) =
      fun t => ψ' t • (G ∘ ψ) t := by
    funext t
    rw [hd, smul_assoc]
    rfl
  rw [hint]
  have hG : ContinuousOn G (Icc 0 1) :=
    hγ.continuous_deriv_one.continuousOn.smul
      ((coefficient_holomorphic ω i).continuousOn.comp hγ.continuous.continuousOn hmem)
  rw [intervalIntegral.integral_comp_smul_deriv' (fun x _ => hψ x) hψ'.continuousOn
    (hG.mono (by
      rw [uIcc_of_le zero_le_one]
      exact image_subset_iff.mpr hmap)), h0, h1]

/-! ### The Tate fibre atlas -/

/-- Codex's differential atlas on the Tate fibre (as in `pzFib`). -/
abbrev tFib (τ : Parameter) : FiniteHolAtlas (Fiber tateBase τ) :=
  plumbingDifferentialAtlas tateBase τ tateP1Atlas tateP1_hcharts
    (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2)

theorem pzFib_eq (m : ℕ) : pzFib m = tFib (pairZeroN₀.parameter m) := rfl

theorem tFib_inl_symm (τ : Parameter) (i : tateP1Atlas.ι) (w : ℂ) :
    ((tFib τ).chart (Sum.inl i)).symm w =
      exteriorInclusion tateBase τ ((extP1.chart i).symm w) := rfl

theorem tFib_inl_apply (τ : Parameter) (i : tateP1Atlas.ι) (x : tateBase.exterior) :
    (tFib τ).chart (Sum.inl i) (exteriorInclusion tateBase τ x) = tateP1Chart i x :=
  tateD_inl_apply τ i x

theorem tFib_inr_apply (τ : Parameter) (z : τ.neck) :
    (tFib τ).chart (Sum.inr ()) (neckInclusion tateBase τ z) = z :=
  tateD_inr_apply τ z

theorem tFib_inr_symm (τ : Parameter) {z : ℂ} (hz : z ∈ τ.neck) :
    ((tFib τ).chart (Sum.inr ())).symm z = neckInclusion tateBase τ ⟨z, hz⟩ :=
  neck_differential_chart_symm tateBase τ tateP1Atlas tateP1_hcharts _ _ hz

theorem tFib_Nref_apply_exterior (τ : Parameter) (x : tateBase.exterior) :
    (tFib τ).chart (Sum.inl tateNref) (exteriorInclusion tateBase τ x) = extCoord x := by
  rw [tFib_inl_apply]
  simp [tateP1Chart_apply, chartSigma, p1Chart, extCoord]

/-- Near a point of `|w| ∈ (1/8, 1/2)`, the transition `chartN → neck` is `w ↦ 2w`. -/
theorem trans_Nref_neck_eventually (τ : Parameter) {w₀ : ℂ} (h1 : 1 / 8 < ‖w₀‖)
    (h2 : ‖2 * w₀‖ < 1) :
    transition (tFib τ).chart (Sum.inl tateNref) (Sum.inr ()) =ᶠ[𝓝 w₀] fun w => 2 * w := by
  have e1 : ∀ᶠ w in 𝓝 w₀, 1 / 8 < ‖w‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt h1
  have e2 : ∀ᶠ w in 𝓝 w₀, ‖2 * w‖ < 1 :=
    (continuous_norm.comp (continuous_const.mul continuous_id)).continuousAt.eventually_lt
      continuousAt_const h2
  filter_upwards [e1, e2] with w hw1 hw2
  have hw8 : ‖w‖ < 8 := by
    rw [norm_mul] at hw2; norm_num at hw2; linarith
  have hext : 1 / 8 < ‖w‖ ∧ ‖w‖ < 8 := ⟨hw1, hw8⟩
  set x := (extP1.chart tateNref).symm w with hxdef
  have hx : (x : ProjLine) = (w : ProjLine) := extP1_N_symm hext
  have hsrc : (x : ProjLine) ∈ tateBase.first.source := by
    change (x : ProjLine) ∈ (scaledChart chartN).source
    rw [hx, mem_scaledChart_source, chartN_coe]
    refine ⟨mem_chartN_source.mpr (OnePoint.coe_ne_infty w), ?_⟩
    rw [norm_mul] at hw2; norm_num at hw2; linarith
  have hfs : x ∈ (firstBranch tateBase τ).source := by
    apply firstBranch_mem_source tateBase τ x hsrc
    rw [tateBase_first_apply, hx, chartN_coe]
    exact hw2
  change (tFib τ).chart (Sum.inr ()) (((tFib τ).chart (Sum.inl tateNref)).symm w) = 2 * w
  rw [tFib_inl_symm, ← hxdef, glue_first tateBase τ x hfs, tFib_inr_apply,
    firstBranch_apply _ _ _ hfs, tateBase_first_apply, hx, chartN_coe]

/-- Near a point of the neck with `|z| ∈ (s, 4s)` (`s = τ` real positive), the transition
`neck → chartN` is `z ↦ 2z/s`. -/
theorem trans_neck_Nref_eventually (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
    {z₀ : ℂ} (h1 : s < ‖z₀‖) (h2 : ‖z₀‖ < 1) (h3 : s / 16 < ‖z₀‖) (h4 : ‖z₀‖ < 4 * s) :
    transition (tFib τ).chart (Sum.inr ()) (Sum.inl tateNref) =ᶠ[𝓝 z₀]
      fun z => 2 * z / s := by
  have e1 : ∀ᶠ z in 𝓝 z₀, s < ‖z‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt h1
  have e2 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 1 :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const h2
  have e3 : ∀ᶠ z in 𝓝 z₀, s / 16 < ‖z‖ :=
    continuousAt_const.eventually_lt continuous_norm.continuousAt h3
  have e4 : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 4 * s :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const h4
  filter_upwards [e1, e2, e3, e4] with z hz1 hz2 hz3 hz4
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; linarith
  have hneck : z ∈ τ.neck := by
    change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact ⟨hz1, hz2⟩
  have hnorm : ‖2 * z / (s : ℂ)‖ = 2 * ‖z‖ / s := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; norm_num
  have hext : 1 / 8 < ‖2 * z / (s : ℂ)‖ ∧ ‖2 * z / (s : ℂ)‖ < 8 := by
    rw [hnorm]
    constructor
    · rw [lt_div_iff₀ hs0]; linarith
    · rw [div_lt_iff₀ hs0]; linarith
  let x : tateBase.exterior := ⟨((2 * z / s : ℂ) : ProjLine), (coe_mem_tateExterior_iff _).mpr hext⟩
  have hw0 : (2 * z / s : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hz0) hsC
  have hS : chartS (x : ProjLine) = (s : ℂ) / (2 * z) := by
    change chartS ((2 * z / s : ℂ) : ProjLine) = _
    rw [chartS_coe hw0, inv_div]
  have hSn : ‖(s : ℂ) / (2 * z)‖ = s / (2 * ‖z‖) := by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]; norm_num
  have hsrc : (x : ProjLine) ∈ tateBase.second.source := by
    change (x : ProjLine) ∈ (scaledChart chartS).source
    rw [mem_scaledChart_source, hS, hSn]
    refine ⟨mem_chartS_source.mpr ?_, ?_⟩
    · intro h
      exact hw0 (OnePoint.coe_injective h)
    · rw [div_lt_one (by positivity)]; linarith
  have hss : x ∈ (secondBranch tateBase τ).source := by
    apply secondBranch_mem_source tateBase τ x hsrc
    rw [tateBase_second_apply, hS, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, div_lt_one (by positivity)]
    exact hz1
  have hsb : secondBranch tateBase τ x = ⟨z, hneck⟩ := by
    apply Subtype.ext
    rw [secondBranch_apply _ _ _ hss, tateBase_second_apply, hS, hs]
    field_simp
  change (tFib τ).chart (Sum.inl tateNref) (((tFib τ).chart (Sum.inr ())).symm z) = 2 * z / s
  rw [tFib_inr_symm τ hneck, ← hsb, ← glue_second tateBase τ x hss, tFib_Nref_apply_exterior]
  exact chartN_coe _

/-! ### A fundamental-domain lemma for `u ↦ q u` -/

theorem zpow_le_self_of_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℤ} (hm : 1 ≤ m) :
    q ^ m ≤ q := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : (0 : ℤ) ≤ m)
  rw [zpow_natCast]
  exact pow_le_of_le_one hq0.le hq1.le (by omega)

/-- Two points of `(A, A/q]` that differ by a factor `qⁿ` (`0 < q < 1`) are equal. -/
theorem fund_dom_eq {A q a b : ℝ} (hA : 0 < A) (hq0 : 0 < q) (hq1 : q < 1)
    (ha : A < a ∧ a ≤ A / q) (hb : A < b ∧ b ≤ A / q) {n : ℤ} (h : b = a * q ^ n) : b = a := by
  have hAq : A / q * q = A := by field_simp
  rcases lt_trichotomy n 0 with hn | hn | hn
  · exfalso
    have h' : a = b * q ^ (-n) := by
      rw [h, mul_assoc, ← zpow_add₀ hq0.ne', add_neg_cancel, zpow_zero, mul_one]
    have hle := zpow_le_self_of_lt_one hq0 hq1 (by omega : 1 ≤ -n)
    have : b * q ^ (-n) ≤ A / q * q :=
      mul_le_mul hb.2 hle (zpow_pos hq0 _).le (by linarith)
    linarith
  · rw [h, hn, zpow_zero, mul_one]
  · exfalso
    have hle := zpow_le_self_of_lt_one hq0 hq1 (by omega : 1 ≤ n)
    have : a * q ^ n ≤ A / q * q := mul_le_mul ha.2 hle (zpow_pos hq0 _).le (by linarith)
    linarith

/-! ### The new B-loop -/

section Loop

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

include hs in
theorem s_lt_sixteenth : s < 1 / 16 := by
  have h := τ.small
  rw [hs, Complex.norm_real, Real.norm_eq_abs] at h
  exact lt_of_le_of_lt (le_abs_self s) h

include hs hr in
theorem s_lt_r_sq : s < r ^ 2 := by
  have := s_lt_sixteenth τ hs
  nlinarith

include hs hs0 hr in
theorem crossingLog_real : crossingLog τ r = ((nL s r : ℝ) : ℂ) := by
  rw [crossingLog, hs, ← Complex.ofReal_log hs0.le, nL]
  push_cast
  ring

include hs hs0 hr in
theorem neckCrossing_real (x : ℝ) :
    neckCrossing τ r x = ((r * Real.exp (nL s r * x) : ℝ) : ℂ) := by
  have hr0 : 0 < r := by linarith
  rw [neckCrossing, crossingExponent, crossingLog_real τ hs hs0 r hr]
  rw [show ((Real.log r : ℝ) : ℂ) + (x : ℂ) * ((nL s r : ℝ) : ℂ) =
    ((Real.log r + nL s r * x : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    Real.exp_add, Real.exp_log hr0]

/-- The reparametrized neck segment `neckCrossing τ r ∘ herm b₀ b₁`. -/
def nkCurve (s : ℝ) (t : ℝ) : ℂ := neckCrossing τ r (herm (b0 s r) (b1 s r) t)

variable (hb : b0 s r + b1 s r ≤ 3)

include hs hs0 hr hr1 in
theorem b0_pos' : 0 < b0 s r := b0_pos hs0 (s_lt_r_sq τ hs r hr) hr hr1

include hs hs0 hr hr1 in
theorem b1_pos' : 0 < b1 s r := b1_pos hs0 (s_lt_r_sq τ hs r hr) hr hr1

theorem nkCurve_contDiff : ContDiff ℝ 1 (nkCurve τ r s) :=
  (neckCrossing_smooth τ r).comp (herm_contDiff _ _)

include hs hs0 hr hr1 hb in
theorem nkCurve_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : nkCurve τ r s t ∈ τ.neck := by
  have hτr : ‖τ.value‖ < r := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    linarith [s_lt_sixteenth τ hs]
  exact neckCrossing_mem τ r (by linarith) hr1 hτr
    (herm_mem (b0_pos' τ hs hs0 r hr hr1) (b1_pos' τ hs hs0 r hr hr1) hb ht)

theorem nkCurve_hasDerivAt (t : ℝ) :
    HasDerivAt (nkCurve τ r s)
      ((herm' (b0 s r) (b1 s r) t : ℂ) *
        (neckCrossing τ r (herm (b0 s r) (b1 s r) t) * crossingLog τ r)) t := by
  have h := (neckCrossing_hasDerivAt τ r (herm (b0 s r) (b1 s r) t)).scomp t
    (herm_hasDerivAt (b0 s r) (b1 s r) t)
  rw [Complex.real_smul] at h
  exact h

theorem nkCurve_zero : nkCurve τ r s 0 = neckCrossing τ r 0 := by simp [nkCurve]

theorem nkCurve_one : nkCurve τ r s 1 = neckCrossing τ r 1 := by simp [nkCurve]

/-- The exterior radial chain of `p1CrossingArc`, pushed into the fibre. -/
abbrev extChain : ChartChain (tFib τ) 0 :=
  exteriorChartChain τ tateP1_hcharts (tateP1_he₁ ▸ tateP1_hcharts tateE1)
    (tateP1_he₂ ▸ tateP1_hcharts tateE2) (p1CrossingChain r hr hr1)

/-- **The chain of the new B-loop**: the exterior radial segment, then the reparametrized neck
segment. -/
def bNewChain : ChartChain (tFib τ) 1 :=
  (extChain τ r hr hr1).appendSegment (Sum.inr ()) (nkCurve τ r s)
    (nkCurve_contDiff τ r) (by
      intro t ht
      change nkCurve τ r s t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
      rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
      exact nkCurve_mem τ hs hs0 r hr hr1 hb (by simpa only [uIcc_of_le zero_le_one] using ht))
    (by
      rw [exteriorChartChain_finish, nkCurve_zero]
      change exteriorInclusion tateBase τ (p1CrossingArc r hr hr1).chain.finish = _
      rw [(p1CrossingArc r hr hr1).finish_eq]
      exact (neck_crossing_chart_start tateBase τ tateP1Atlas tateP1_hcharts _ _ r hr hr1).symm)

theorem bNewChain_closed :
    (bNewChain τ hs hs0 r hr hr1 hb).finish = (bNewChain τ hs hs0 r hr hr1 hb).start := by
  rw [bNewChain, ChartChain.appendSegment_finish, ChartChain.appendSegment_start,
    exteriorChartChain_start, nkCurve_one,
    neck_crossing_chart_finish tateBase τ tateP1Atlas tateP1_hcharts _ _ r hr hr1]
  change _ = exteriorInclusion tateBase τ (p1CrossingArc r hr hr1).chain.start
  rw [(p1CrossingArc r hr hr1).start_eq]

theorem bNewChain_index0 : (bNewChain τ hs hs0 r hr hr1 hb).index 0 = Sum.inl tateNref := by
  change Fin.lastCases (motive := fun _ => (tFib τ).ι) (Sum.inr ()) (extChain τ r hr hr1).index ((0 : Fin 1).castSucc) = _
  rw [Fin.lastCases_castSucc]
  rfl

theorem bNewChain_curve0 : (bNewChain τ hs hs0 r hr hr1 hb).curve 0 = radialSeg r := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (nkCurve τ r s) (extChain τ r hr hr1).curve ((0 : Fin 1).castSucc) = _
  rw [Fin.lastCases_castSucc]
  rfl

theorem bNewChain_index1 : (bNewChain τ hs hs0 r hr hr1 hb).index 1 = Sum.inr () := by
  change Fin.lastCases (motive := fun _ => (tFib τ).ι) (Sum.inr ()) (extChain τ r hr hr1).index (Fin.last 1) = _
  rw [Fin.lastCases_last]

theorem bNewChain_curve1 : (bNewChain τ hs hs0 r hr hr1 hb).curve 1 = nkCurve τ r s := by
  change Fin.lastCases (motive := fun _ => ℝ → ℂ) (nkCurve τ r s) (extChain τ r hr hr1).curve (Fin.last 1) = _
  rw [Fin.lastCases_last]

theorem radialSeg_hasDerivAt (t : ℝ) : HasDerivAt (radialSeg r) ((v0 r : ℝ) : ℂ) t := by
  have h := (((hasDerivAt_id t).mul_const (r / 2 - 2 / r)).const_add (2 / r)).ofReal_comp
  have e : radialSeg r = fun x : ℝ => (((2 / r + id x * (r / 2 - 2 / r)) : ℝ) : ℂ) := rfl
  rw [e]
  convert h using 1
  simp [v0]

theorem radialSeg_one : radialSeg r 1 = ((r / 2 : ℝ) : ℂ) := by
  simp only [radialSeg]; congr 1; ring

theorem radialSeg_zero : radialSeg r 0 = ((2 / r : ℝ) : ℂ) := by
  simp only [radialSeg]; congr 1; ring

include hs hs0 hr hr1 in
theorem nL_ne_zero : nL s r ≠ 0 := (nL_neg hs0 (s_lt_r_sq τ hs r hr)).ne

include hs hs0 hr hr1 in
theorem v0_ne_zero : v0 r ≠ 0 := (v0_neg hr hr1).ne

theorem bNew_regular : ∀ k, ∀ t ∈ uIcc (0 : ℝ) 1,
    deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve k) t ≠ 0 := by
  intro k t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [bNewChain_curve0, (radialSeg_hasDerivAt r t).deriv]
    exact_mod_cast v0_ne_zero τ hs hs0 r hr hr1
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Fin.succ_zero_eq_one, bNewChain_curve1, (nkCurve_hasDerivAt τ r t).deriv,
      crossingLog_real τ hs hs0 r hr]
    refine mul_ne_zero ?_ (mul_ne_zero (neckCrossing_ne_zero _ _ _) ?_)
    · exact_mod_cast (herm'_pos (b0_pos' τ hs hs0 r hr hr1) (b1_pos' τ hs hs0 r hr hr1) hb ht').ne'
    · exact_mod_cast nL_ne_zero τ hs hs0 r hr hr1

theorem deriv_two_mul (w : ℂ) : deriv (fun w : ℂ => 2 * w) w = 2 := by
  simpa using ((hasDerivAt_id w).const_mul (2 : ℂ)).deriv

theorem deriv_two_mul_div (c w : ℂ) : deriv (fun w : ℂ => 2 * w / c) w = 2 / c := by
  simpa using (((hasDerivAt_id w).const_mul (2 : ℂ)).div_const c).deriv

theorem bNew_join : ∀ k : Fin 1,
    deriv (transition (tFib τ).chart ((bNewChain τ hs hs0 r hr hr1 hb).index k.castSucc)
        ((bNewChain τ hs hs0 r hr hr1 hb).index k.succ))
        ((bNewChain τ hs hs0 r hr hr1 hb).curve k.castSucc 1) *
      deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve k.castSucc) 1 =
      deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve k.succ) 0 := by
  intro k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  have hr0 : 0 < r := by linarith
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, bNewChain_index0, bNewChain_index1,
    bNewChain_curve0, bNewChain_curve1, radialSeg_one]
  have h1 : 1 / 8 < ‖((r / 2 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have h2 : ‖2 * ((r / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; norm_num
    linarith
  rw [(trans_Nref_neck_eventually τ h1 h2).deriv_eq, deriv_two_mul,
    (radialSeg_hasDerivAt r 1).deriv, (nkCurve_hasDerivAt τ r 0).deriv, herm_zero, herm'_zero,
    neckCrossing_zero τ r hr0, crossingLog_real τ hs hs0 r hr, b0]
  have hL : ((nL s r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast nL_ne_zero τ hs hs0 r hr hr1
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  push_cast
  field_simp

theorem bNew_seam :
    deriv (transition (tFib τ).chart
        ((bNewChain τ hs hs0 r hr hr1 hb).index (Fin.last 1))
        ((bNewChain τ hs hs0 r hr hr1 hb).index 0))
        ((bNewChain τ hs hs0 r hr hr1 hb).curve (Fin.last 1) 1) *
      deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve (Fin.last 1)) 1 =
      deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve 0) 0 := by
  have hr0 : 0 < r := by linarith
  have hsl := s_lt_sixteenth τ hs
  rw [show (Fin.last 1 : Fin 2) = 1 from rfl, bNewChain_index0, bNewChain_index1,
    bNewChain_curve0, bNewChain_curve1]
  have hpt : nkCurve τ r s 1 = ((s / r : ℝ) : ℂ) := by
    rw [nkCurve_one, neckCrossing_one τ r hr0, hs]; push_cast; rfl
  have hn : ‖((s / r : ℝ) : ℂ)‖ = s / r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : s < ‖((s / r : ℝ) : ℂ)‖ := by
    rw [hn, lt_div_iff₀ hr0]; nlinarith
  have h2 : ‖((s / r : ℝ) : ℂ)‖ < 1 := by
    rw [hn, div_lt_one hr0]; linarith
  have h3 : s / 16 < ‖((s / r : ℝ) : ℂ)‖ := by
    rw [hn, div_lt_div_iff₀ (by norm_num) hr0]; nlinarith
  have h4 : ‖((s / r : ℝ) : ℂ)‖ < 4 * s := by
    rw [hn, div_lt_iff₀ hr0]; nlinarith
  rw [hpt, (trans_neck_Nref_eventually τ hs hs0 h1 h2 h3 h4).deriv_eq, deriv_two_mul_div,
    (nkCurve_hasDerivAt τ r 1).deriv, herm_one, herm'_one, neckCrossing_one τ r hr0, hs,
    crossingLog_real τ hs hs0 r hr, (radialSeg_hasDerivAt r 0).deriv, b1]
  have hL : ((nL s r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast nL_ne_zero τ hs hs0 r hr hr1
  have hr0' : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  push_cast
  field_simp

/-! #### Injectivity through the Tate map -/

/-- The real multiplicative coordinate of the point at time `t` of segment `k`. -/
def bNewU (s : ℝ) (k : Fin 2) (t : ℝ) : ℝ :=
  if (k : ℕ) = 0 then 2 * (2 / r + t * v0 r) else r * Real.exp (nL s r * herm (b0 s r) (b1 s r) t)

theorem bNew_tateMap (k : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tateMap τ (((tFib τ).chart ((bNewChain τ hs hs0 r hr hr1 hb).index k)).symm
      ((bNewChain τ hs hs0 r hr hr1 hb).curve k t)) = tateE τ ((bNewU r s k t : ℝ) : ℂ) := by
  have ht' : t ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le zero_le_one]
  refine Fin.cases ?_ (fun j => ?_) k
  · rw [bNewChain_index0, bNewChain_curve0, tFib_inl_symm, tateMap_exterior]
    congr 1
    change 2 * chartN _ = _
    rw [extP1_N_symm (radialSeg_mem r hr hr1 ht'), chartN_coe, radialSeg, bNewU, v0]
    simp
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [Fin.succ_zero_eq_one, bNewChain_index1, bNewChain_curve1,
      tFib_inr_symm τ (nkCurve_mem τ hs hs0 r hr hr1 hb ht), tateMap_neck]
    congr 1
    change nkCurve τ r s t = _
    rw [nkCurve, neckCrossing_real τ hs hs0 r hr, bNewU]
    simp

include hs0 hr in
theorem exp_nL : Real.exp (nL s r) = s / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  rw [nL, Real.exp_sub, Real.exp_log hs0, show 2 * Real.log r = Real.log (r ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity)]

include hs0 in
theorem fund_bound : s / r / (s / 4) = 4 / r := by
  field_simp

include hs hs0 hr hr1 hb in
theorem bNewU_range (k : Fin 2) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    s / r < bNewU r s k t ∧ bNewU r s k t ≤ s / r / (s / 4) := by
  have hr0 : 0 < r := by linarith
  have hsr := s_lt_r_sq τ hs r hr
  rw [fund_bound hs0]
  have hsr' : s / r < r := by rw [div_lt_iff₀ hr0]; nlinarith
  have hr4 : r ≤ 4 / r := by rw [le_div_iff₀ hr0]; nlinarith
  unfold bNewU
  split_ifs with hk
  · have hv := v0_neg hr hr1
    have e : 2 * (2 / r + t * v0 r) = 4 / r + t * (2 * v0 r) := by ring
    have e2 : 4 / r + 2 * v0 r = r := by unfold v0; field_simp; ring
    rw [e]
    constructor
    · have : t * (2 * v0 r) > 1 * (2 * v0 r) := by
        apply mul_lt_mul_of_neg_right ht.2 (by linarith)
      linarith
    · have : t * (2 * v0 r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 (by linarith)
      linarith
  · have hL := nL_neg hs0 hsr
    have hh := herm_mem (b0_pos' τ hs hs0 r hr hr1) (b1_pos' τ hs hs0 r hr hr1) hb
      (Ico_subset_Icc_self ht)
    have hh1 := herm_lt_one (b0_pos' τ hs hs0 r hr hr1) (b1_pos' τ hs hs0 r hr hr1) hb ht
    constructor
    · have h1 : nL s r < nL s r * herm (b0 s r) (b1 s r) t := by nlinarith
      have h2 := Real.exp_lt_exp.mpr h1
      rw [exp_nL hs0 r hr] at h2
      have : r * (s / r ^ 2) = s / r := by field_simp
      rw [← this]
      exact mul_lt_mul_of_pos_left h2 hr0
    · have h1 : nL s r * herm (b0 s r) (b1 s r) t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL.le hh.1
      have h2 : Real.exp (nL s r * herm (b0 s r) (b1 s r) t) ≤ 1 := Real.exp_le_one_iff.mpr h1
      nlinarith

include hs hs0 hr hr1 hb in
/-- The real coordinates on the two segments determine the parameter. -/
theorem bNewU_inj {k l : Fin 2} {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) (hb' : b ∈ Ico (0 : ℝ) 1)
    (h : bNewU r s k a = bNewU r s l b) : k = l ∧ a = b := by
  have hr0 : 0 < r := by linarith
  have hsr := s_lt_r_sq τ hs r hr
  have hv := v0_neg hr hr1
  have hb0 := b0_pos' τ hs hs0 r hr hr1
  have hb1 := b1_pos' τ hs hs0 r hr hr1
  -- segment `0` lies in `(r, 4/r]`, segment `1` in `(s/r, r]`
  have r0 : ∀ t ∈ Ico (0 : ℝ) 1, r < 2 * (2 / r + t * v0 r) := by
    intro t ht
    have e2 : 4 / r + 2 * v0 r = r := by unfold v0; field_simp; ring
    have : t * (2 * v0 r) > 1 * (2 * v0 r) := mul_lt_mul_of_neg_right ht.2 (by linarith)
    have e : 2 * (2 / r + t * v0 r) = 4 / r + t * (2 * v0 r) := by ring
    linarith
  have r1 : ∀ t ∈ Ico (0 : ℝ) 1, r * Real.exp (nL s r * herm (b0 s r) (b1 s r) t) ≤ r := by
    intro t ht
    have hh := herm_mem hb0 hb1 hb (Ico_subset_Icc_self ht)
    have h1 : nL s r * herm (b0 s r) (b1 s r) t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (nL_neg hs0 hsr).le hh.1
    have h2 := Real.exp_le_one_iff.mpr h1
    nlinarith
  revert h
  refine Fin.cases ?_ (fun j => ?_) k <;> refine Fin.cases ?_ (fun j' => ?_) l
  · intro h
    simp only [bNewU, Fin.val_zero, if_true] at h
    refine ⟨rfl, ?_⟩
    have : (a - b) * (2 * v0 r) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' (by linarith)
  · intro h
    simp only [bNewU, Fin.val_zero, Fin.val_succ, if_true] at h
    simp at h
    exfalso
    linarith [r0 a ha, r1 b hb']
  · intro h
    simp only [bNewU, Fin.val_zero, Fin.val_succ, if_true] at h
    simp at h
    exfalso
    linarith [r0 b hb', r1 a ha]
  · intro h
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain rfl : j' = 0 := Subsingleton.elim _ _
    simp only [bNewU, Fin.val_succ] at h
    simp at h
    refine ⟨rfl, ?_⟩
    have h3 : herm (b0 s r) (b1 s r) a = herm (b0 s r) (b1 s r) b := by
      rcases h with (h | h) | h
      · exact h
      · exact absurd h (nL_ne_zero τ hs hs0 r hr hr1)
      · exact absurd h hr0.ne'
    exact (herm_strictMonoOn hb0 hb1 hb).injOn (Ico_subset_Icc_self ha)
      (Ico_subset_Icc_self hb') h3

theorem bNew_injective : ∀ (k l : Fin (1 + 1)) (a b : ℝ), a ∈ Ico (0 : ℝ) 1 →
    b ∈ Ico (0 : ℝ) 1 →
    ((tFib τ).chart ((bNewChain τ hs hs0 r hr hr1 hb).index k)).symm
        ((bNewChain τ hs hs0 r hr hr1 hb).curve k a) =
      ((tFib τ).chart ((bNewChain τ hs hs0 r hr hr1 hb).index l)).symm
        ((bNewChain τ hs hs0 r hr hr1 hb).curve l b) → k = l ∧ a = b := by
  intro k l a b ha hb' h
  have hr0 : 0 < r := by linarith
  have h1 := congrArg (tateMap τ) h
  rw [bNew_tateMap τ hs hs0 r hr hr1 hb k (Ico_subset_Icc_self ha),
    bNew_tateMap τ hs hs0 r hr hr1 hb l (Ico_subset_Icc_self hb')] at h1
  have rk := bNewU_range τ hs hs0 r hr hr1 hb k ha
  have rl := bNewU_range τ hs hs0 r hr hr1 hb l hb'
  have hA : 0 < s / r := by positivity
  have hu : ((bNewU r s k a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : bNewU r s k a ≠ 0)
  have hv : ((bNewU r s l b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : bNewU r s l b ≠ 0)
  obtain ⟨n, hn⟩ := tateE_eq_iff hu hv h1
  have hq : tateQ τ = ((s / 4 : ℝ) : ℂ) := by rw [tateQ, hs]; push_cast; ring
  rw [hq] at hn
  have hn' : bNewU r s l b = bNewU r s k a * (s / 4) ^ n := by exact_mod_cast hn
  have hsl := s_lt_sixteenth τ hs
  have he := fund_dom_eq hA (by positivity : 0 < s / 4) (by linarith) rk rl hn'
  exact bNewU_inj τ hs hs0 r hr hr1 hb ha hb' he.symm

/-- **The new B-loop** of the Tate fibre with real positive parameter: an embedded C¹ loop
(exterior radial segment `z = 2/r → r/2`, then the neck segment `z₁ = r → s/r`
reparametrized by `herm b₀ b₁`). -/
def bNewLoop : ArithCoh.Theta.EmbeddedLoop (tFib τ) where
  len := 1
  chain := bNewChain τ hs hs0 r hr hr1 hb
  closed := bNewChain_closed τ hs hs0 r hr hr1 hb
  regular := bNew_regular τ hs hs0 r hr hr1 hb
  velocity_join := bNew_join τ hs hs0 r hr hr1 hb
  velocity_seam := bNew_seam τ hs hs0 r hr hr1 hb
  injective := bNew_injective τ hs hs0 r hr hr1 hb

theorem bNewLoop_chain :
    (bNewLoop τ hs hs0 r hr hr1 hb).chain = bNewChain τ hs hs0 r hr hr1 hb := rfl

/-- **The periods of the new B-loop are those of Codex's crossing chain**, for every
differential. -/
theorem bNewChain_integral (ω : Differential (tFib τ) ℂ) :
    (bNewChain τ hs hs0 r hr hr1 hb).integral ω =
      ((p1CrossingArc r hr hr1).chartChain tateBase τ tateP1Atlas tateP1_hcharts
        (tateP1_he₁ ▸ tateP1_hcharts tateE1) (tateP1_he₂ ▸ tateP1_hcharts tateE2)).integral ω := by
  have hr0 : 0 < r := by linarith
  have hb0 := b0_pos' τ hs hs0 r hr hr1
  have hb1 := b1_pos' τ hs hs0 r hr hr1
  have hτr : ‖τ.value‖ < r := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    linarith [s_lt_sixteenth τ hs]
  rw [bNewChain, ChartChain.appendSegment_integral, CrossingArc.chartChain_integral]
  congr 1
  have hmem : MapsTo (neckCrossing τ r) (Icc (0 : ℝ) 1) ((tFib τ).chart (Sum.inr ())).target := by
    intro t ht
    change neckCrossing τ r t ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact neckCrossing_mem τ r hr0 hr1 hτr ht
  exact period_comp_reparam ω (Sum.inr ()) (neckCrossing τ r) (neckCrossing_smooth τ r) hmem
    (herm (b0 s r) (b1 s r)) (herm' (b0 s r) (b1 s r)) (herm_hasDerivAt _ _)
    (by unfold herm'; fun_prop) (herm_zero _ _) (herm_one _ _)
    (fun t ht => herm_mem hb0 hb1 hb ht)

end Loop

end ArithCoh.Jorgenson.Degeneration.PairZero
