module

public import RequestProject.Jorgenson.Gluing.CapModeExist
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Capped inputs, part 2: one-dimensional mode analysis for the cap DtN identification (T6)

For the cap mode equation of `S + μ` in the cylinder variable `s = log|z|`
(`u'' = φ' u' + (ν² − νφ' + 4μ e^{2φ}) u`, `φ = capPhi δ`):

* `modeW` (`W = e^{-φ}(u' − νu)`, `W' = −νW + 4μ e^{φ} u`, `modeW_hasDerivAt`);
* **`mode_lower`** (one-dimensional Dirichlet principle on `[a, S]`): for every `C¹` function `f`
  and every constant `c`, with `h = f − c u`,
  `c² (B(S) − B(a)) + 2c (¼W(S)h(S) − ¼W(a)h(a)) ≤ ∫_a^S (¼e^{-φ}(f' − νf)² + μe^{φ}f²)`;
* tip asymptotics of the constructed solutions `capModeSolutions` (`conjV_eventually`,
  **`conjV'_tendsto`**: `v' → 0` at the tip, by convexity `v'' = V_ν v ≥ 0`;
  `modeW_mul_tendsto`: `W(a) e^{a/2} F(a) → 0` for bounded `F`);
* smoothness of the constructed solutions (`capConjV_contDiff`, `capModeU_contDiff`);
* **`cutoff_energy_le`**: the energy of a cut-off mode solution `χ u` on `[a, S]` is at most
  `B(S) + B(b) − 2B(a) + ½K² ∫_a^b e^{-φ} u²` (`χ = 1` on `[b, S]`, `|χ'| ≤ K`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedInputs

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.CapModeExist

/-! ### The flux and the one-dimensional Dirichlet principle -/

/-- The flux `W = e^{-φ}(u' − νu)` (so that `B = ¼ W u`). -/
def modeW (ν : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (-p s) * (u' s - ν * u s)

theorem capModeBoundary_eq_modeW (ν : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) :
    capModeBoundary ν p u u' s = 1 / 4 * modeW ν p u u' s * u s := by
  unfold capModeBoundary modeW; ring

theorem modeW_hasDerivAt {ν μ s : ℝ} {p p' u u' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s) :
    HasDerivAt (modeW ν p u u') (-ν * modeW ν p u u' s + 4 * μ * Real.exp (p s) * u s) s := by
  have h := (hp.neg.exp).mul (hu'.sub (hu.const_mul ν))
  unfold modeW
  convert h using 1
  have hE : Real.exp (-p s) * Real.exp (2 * p s) = Real.exp (p s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.neg_apply, Pi.sub_apply]
  linear_combination (-(4 * μ * u s)) * hE

/-- The cross density `¼ W (h' − νh) + μ e^{φ} u h`. -/
def modeCross (ν μ : ℝ) (p u u' h h' : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / 4 * modeW ν p u u' s * (h' s - ν * h s) + μ * Real.exp (p s) * u s * h s

theorem modeCross_hasDerivAt {ν μ s : ℝ} {p p' u u' h h' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s)
    (hh : HasDerivAt h (h' s) s) :
    HasDerivAt (fun s => 1 / 4 * modeW ν p u u' s * h s) (modeCross ν μ p u u' h h' s) s := by
  have h1 := ((modeW_hasDerivAt hp hu hu').const_mul (1 / 4 : ℝ)).mul hh
  convert h1 using 1
  unfold modeCross
  ring

theorem capModeEnergyDensity_nonneg {ν μ : ℝ} (hμ : 0 ≤ μ) (p u u' : ℝ → ℝ) (s : ℝ) :
    0 ≤ capModeEnergyDensity ν μ p u u' s := by
  unfold capModeEnergyDensity
  have := Real.exp_pos (-p s)
  have := Real.exp_pos (p s)
  positivity

theorem capModeEnergyDensity_split (ν μ c : ℝ) (p u u' f f' : ℝ → ℝ) (s : ℝ) :
    capModeEnergyDensity ν μ p f f' s =
      c ^ 2 * capModeEnergyDensity ν μ p u u' s +
        2 * c * modeCross ν μ p u u' (fun s => f s - c * u s) (fun s => f' s - c * u' s) s +
        capModeEnergyDensity ν μ p (fun s => f s - c * u s) (fun s => f' s - c * u' s) s := by
  unfold capModeEnergyDensity modeCross modeW
  have hE : Real.exp (-p s) * Real.exp (p s) = 1 := by rw [← Real.exp_add]; simp
  ring

theorem continuousOn_capModeEnergyDensity {ν μ a S : ℝ} {p u u' : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a S)) (hu : ContinuousOn u (Icc a S))
    (hu' : ContinuousOn u' (Icc a S)) :
    ContinuousOn (capModeEnergyDensity ν μ p u u') (Icc a S) := by
  unfold capModeEnergyDensity
  exact ((continuousOn_const.mul (hp.neg.rexp)).mul ((hu'.sub (continuousOn_const.mul hu)).pow 2)).add
    ((continuousOn_const.mul hp.rexp).mul (hu.pow 2))

/-- **The one-dimensional Dirichlet principle on `[a, S]`.** -/
theorem mode_lower {ν μ a S c : ℝ} (hμ : 0 ≤ μ) (haS : a ≤ S) {p p' u u' f f' : ℝ → ℝ}
    (hp : ∀ s ∈ Icc a S, HasDerivAt p (p' s) s) (hu : ∀ s ∈ Icc a S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Icc a S, HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s)
    (hf : ∀ s ∈ Icc a S, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Icc a S)) :
    c ^ 2 * (capModeBoundary ν p u u' S - capModeBoundary ν p u u' a) +
        2 * c * (1 / 4 * modeW ν p u u' S * (f S - c * u S) -
          1 / 4 * modeW ν p u u' a * (f a - c * u a)) ≤
      ∫ s in a..S, capModeEnergyDensity ν μ p f f' s := by
  set h : ℝ → ℝ := fun s => f s - c * u s with hh
  set h' : ℝ → ℝ := fun s => f' s - c * u' s with hh'
  have cp : ContinuousOn p (Icc a S) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (Icc a S) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have cu' : ContinuousOn u' (Icc a S) := fun s hs => (hu' s hs).continuousAt.continuousWithinAt
  have cf : ContinuousOn f (Icc a S) := fun s hs => (hf s hs).continuousAt.continuousWithinAt
  have ch : ContinuousOn h (Icc a S) := cf.sub (continuousOn_const.mul cu)
  have ch' : ContinuousOn h' (Icc a S) := hf'.sub (continuousOn_const.mul cu')
  have iu : IntervalIntegrable (capModeEnergyDensity ν μ p u u') volume a S :=
    (continuousOn_capModeEnergyDensity cp cu cu').intervalIntegrable_of_Icc haS
  have ihh : IntervalIntegrable (capModeEnergyDensity ν μ p h h') volume a S :=
    (continuousOn_capModeEnergyDensity cp ch ch').intervalIntegrable_of_Icc haS
  have cX : ContinuousOn (modeCross ν μ p u u' h h') (Icc a S) := by
    unfold modeCross modeW
    exact ((continuousOn_const.mul ((cp.neg.rexp).mul (cu'.sub (continuousOn_const.mul cu)))).mul
      (ch'.sub (continuousOn_const.mul ch))).add
      (((continuousOn_const.mul cp.rexp).mul cu).mul ch)
  have iX : IntervalIntegrable (modeCross ν μ p u u' h h') volume a S :=
    cX.intervalIntegrable_of_Icc haS
  have eu := capMode_energy_eq haS hp hu hu'
  have eX : ∫ s in a..S, modeCross ν μ p u u' h h' s =
      1 / 4 * modeW ν p u u' S * h S - 1 / 4 * modeW ν p u u' a * h a := by
    refine integral_eq_sub_of_hasDerivAt (f := fun s => 1 / 4 * modeW ν p u u' s * h s)
      (fun s hs => ?_) iX
    rw [uIcc_of_le haS] at hs
    exact modeCross_hasDerivAt (hp s hs) (hu s hs) (hu' s hs)
      (((hf s hs).sub ((hu s hs).const_mul c)))
  have hnn : 0 ≤ ∫ s in a..S, capModeEnergyDensity ν μ p h h' s :=
    integral_nonneg haS fun s _ => capModeEnergyDensity_nonneg hμ _ _ _ s
  have hsplit : ∫ s in a..S, capModeEnergyDensity ν μ p f f' s =
      c ^ 2 * (∫ s in a..S, capModeEnergyDensity ν μ p u u' s) +
        2 * c * (∫ s in a..S, modeCross ν μ p u u' h h' s) +
        ∫ s in a..S, capModeEnergyDensity ν μ p h h' s := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← integral_add (iu.const_mul _) (iX.const_mul _),
      ← integral_add ((iu.const_mul _).add (iX.const_mul _)) ihh]
    refine integral_congr fun s _ => ?_
    exact capModeEnergyDensity_split ν μ c p u u' f f' s
  rw [hsplit, eu, eX]
  linarith

/-! ### Tip asymptotics of the constructed solutions -/

section Tip

variable {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ)

include hδ in
/-- Near the tip `0 < v ≤ 2`. -/
theorem conjV_eventually :
    ∀ᶠ s in atBot, 0 < capConjV hδ hμ n s ∧ capConjV hδ hμ n s ≤ 2 := by
  obtain ⟨-, -, -, hnorm, -⟩ := capConjV_spec hδ hμ n
  filter_upwards [hnorm.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3 / 2)), eventually_le_atBot 0] with s h1 h0
  have hv : capConjV hδ hμ n s = Real.exp (|(n : ℝ)| * s) *
      (Real.exp (-(|(n : ℝ)| * s)) * capConjV hδ hμ n s) := by
    rw [← mul_assoc, ← Real.exp_add]; simp
  have he : Real.exp (|(n : ℝ)| * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) h0)
  have hp := Real.exp_pos (|(n : ℝ)| * s)
  obtain ⟨h1l, h1r⟩ := h1
  rw [hv]
  constructor
  · exact mul_pos hp (by linarith)
  · nlinarith

/-- **`v' → 0` at the tip** (convexity of `v`, `v'' = V_ν v ≥ 0`, `0 < v ≤ 2`). -/
theorem conjV'_tendsto : Tendsto (capConjV' hδ hμ n) atBot (𝓝 0) := by
  obtain ⟨hv, hv', -, -, -⟩ := capConjV_spec hδ hμ n
  set v := capConjV hδ hμ n
  set v' := capConjV' hδ hμ n
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 (conjV_eventually hδ hμ n)
  have hmono : MonotoneOn v' (Iic s₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic s₁)
      (fun s _ => (hv' s).continuousAt.continuousWithinAt)
      (fun s _ => (hv' s).hasDerivWithinAt) fun s hs => ?_
    rw [interior_Iic] at hs
    exact mul_nonneg (capModePotential_nonneg hμ (capPhiDD_nonpos hδ s)) (hs₁ s hs.le).1.le
  have hcont : Continuous v := continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  -- slope bound by MVT
  have hslope : ∀ s t, s < t → ∃ ξ ∈ Ioo s t, v' ξ = (v t - v s) / (t - s) := fun s t hst =>
    exists_hasDerivAt_eq_slope v v' hst hcont.continuousOn fun x _ => hv x
  -- `v' ≥ 0` on `Iic s₁`
  have hnn : ∀ t ≤ s₁, 0 ≤ v' t := by
    intro t ht
    by_contra hneg
    push_neg at hneg
    set k : ℝ := 4 / (-v' t)
    have hk : 0 < k := div_pos (by norm_num) (by linarith)
    obtain ⟨ξ, hξ, hξe⟩ := hslope (t - k) t (by linarith)
    have hle : v' ξ ≤ v' t := hmono (show ξ ∈ Iic s₁ by simp only [mem_Iic]; linarith [hξ.2])
      (show t ∈ Iic s₁ from ht) hξ.2.le
    have h1 := hs₁ t ht
    have h2 := hs₁ (t - k) (by linarith)
    rw [hξe, show t - (t - k) = k by ring, div_le_iff₀ hk] at hle
    have hkv : v' t * k = -4 := by
      simp only [k]; rw [mul_div_assoc', div_eq_iff (by linarith)]; ring
    linarith [h1.1, h2.2]
  -- `v'` gets small
  have hsmall : ∀ ε > 0, ∃ s₂ ≤ s₁, v' s₂ < ε := by
    intro ε hε
    by_contra hcon
    push_neg at hcon
    set s := s₁ - 3 / ε
    have hs : s < s₁ := by simp only [s]; linarith [div_pos (by norm_num : (0 : ℝ) < 3) hε]
    obtain ⟨ξ, hξ, hξe⟩ := hslope s s₁ hs
    have hge := hcon ξ hξ.2.le
    rw [hξe, le_div_iff₀ (by linarith), show s₁ - s = 3 / ε by simp only [s]; ring] at hge
    have e3 : ε * (3 / ε) = 3 := by field_simp
    have h1 := hs₁ s₁ le_rfl
    have h2 := hs₁ s hs.le
    linarith [h1.2, h2.1]
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_le_atBot s₁] with s hs
    exact hb.trans_le (hnn s hs)
  · obtain ⟨s₂, hs₂, hv₂⟩ := hsmall b hb
    filter_upwards [eventually_le_atBot s₂] with s hs
    exact (hmono (show s ∈ Iic s₁ from hs.trans hs₂) (show s₂ ∈ Iic s₁ from hs₂) hs).trans_lt hv₂

/-- `(φ'/2 − ν) v → 0` at the tip. -/
theorem conjV_mix_tendsto :
    Tendsto (fun s => (capPhiD δ s / 2 - ((n : ℝ) + 1 / 2)) * capConjV hδ hμ n s) atBot (𝓝 0) := by
  obtain ⟨-, -, -, hnorm, -⟩ := capConjV_spec hδ hμ n
  have hD := tendsto_capPhiD_atBot hδ
  rcases eq_or_ne n 0 with rfl | hn
  · have hv : Tendsto (capConjV hδ hμ 0) atBot (𝓝 1) := by simpa using hnorm
    have h := ((hD.div_const 2).sub_const ((0 : ℤ) + 1 / 2 : ℝ)).mul hv
    norm_num at h
    simpa using h
  · have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have he : Tendsto (fun s => Real.exp (|(n : ℝ)| * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hpos)
    have hv : Tendsto (capConjV hδ hμ n) atBot (𝓝 0) := by
      have := he.mul hnorm
      rw [zero_mul] at this
      refine this.congr fun s => ?_
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h := ((hD.div_const 2).sub_const ((n : ℝ) + 1 / 2)).mul hv
    simpa using h

/-- The flux in conjugated variables: `W = e^{-φ/2}(v' + (φ'/2 − ν) v)`. -/
theorem modeW_unconj (ν : ℝ) (v v' : ℝ → ℝ) (s : ℝ) :
    modeW ν (capPhi δ) (capUnconj δ v) (capUnconjD δ v v') s =
      Real.exp (-(capPhi δ s / 2)) * (v' s + (capPhiD δ s / 2 - ν) * v s) := by
  have he : Real.exp (-capPhi δ s) * Real.exp (capPhi δ s / 2) = Real.exp (-(capPhi δ s / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [modeW, capUnconj, capUnconjD]
  linear_combination (v' s + (capPhiD δ s / 2 - ν) * v s) * he

theorem exp_half_le_one_add (x : ℝ) : Real.exp (x / 2) ≤ 1 + Real.exp x := by
  rcases le_or_gt x 0 with h | h
  · have : Real.exp (x / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith [Real.exp_pos x]
  · have : Real.exp (x / 2) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **The tip boundary term of the Dirichlet principle vanishes**: for `F` bounded near the tip,
`W(a) e^{a/2} F(a) → 0`. -/
theorem modeW_mul_tendsto {F : ℝ → ℝ} {M : ℝ} (hF : ∀ᶠ s in atBot, |F s| ≤ M) :
    Tendsto (fun s => modeW ((n : ℝ) + 1 / 2) (capPhi δ) ((capModeSolutions hδ hμ 0).u n)
      ((capModeSolutions hδ hμ 0).u' n) s * (Real.exp (s / 2) * F s)) atBot (𝓝 0) := by
  set K := δ * Real.exp ((Real.log 2 - capConst) / 2)
  have hlim : Tendsto (fun s => (1 + K) * M * |capConjV' hδ hμ n s +
      (capPhiD δ s / 2 - ((n : ℝ) + 1 / 2)) * capConjV hδ hμ n s|) atBot (𝓝 0) := by
    have h := ((conjV'_tendsto hδ hμ n).add (conjV_mix_tendsto hδ hμ n)).abs.const_mul
      ((1 + K) * M)
    simpa using h
  have hτ1 : ∀ᶠ s in atBot, capTau δ s ≤ 1 :=
    (capTau_tendsto_atBot δ).eventually (Iic_mem_nhds (by norm_num))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hF, hτ1] with s hFs hτ
  change ‖modeW _ (capPhi δ) (capUnconj δ (capConjV hδ hμ n))
    (capUnconjD δ (capConjV hδ hμ n) (capConjV' hδ hμ n)) s * _‖ ≤ _
  rw [modeW_unconj, Real.norm_eq_abs]
  have hM : 0 ≤ M := (abs_nonneg _).trans hFs
  have hE : Real.exp (-(capPhi δ s / 2)) * Real.exp (s / 2) = Real.exp ((s - capPhi δ s) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hEb : Real.exp ((s - capPhi δ s) / 2) ≤ 1 + K :=
    (exp_half_le_one_add _).trans (by linarith [exp_sub_capPhi_le hδ hτ])
  set X := capConjV' hδ hμ n s + (capPhiD δ s / 2 - ((n : ℝ) + 1 / 2)) * capConjV hδ hμ n s
  have e : Real.exp (-(capPhi δ s / 2)) * X * (Real.exp (s / 2) * F s) =
      Real.exp ((s - capPhi δ s) / 2) * X * F s := by
    rw [← hE]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hX := abs_nonneg X
  calc Real.exp ((s - capPhi δ s) / 2) * |X| * |F s| ≤ (1 + K) * |X| * M := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hEb hX) hFs (abs_nonneg _)
        exact mul_nonneg (by have := Real.exp_pos ((s - capPhi δ s) / 2); positivity) hX
    _ = (1 + K) * M * |X| := by ring

end Tip

/-! ### Smoothness of the constructed solutions -/

section Smooth

variable {δ : ℝ} (hδ : 0 < δ)

include hδ in
theorem capTau_contDiff : ContDiff ℝ ∞ (capTau δ) := by
  unfold capTau
  exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).div_const _

include hδ in
theorem capTau_add_one_ne (s : ℝ) : capTau δ s + 1 ≠ 0 := by
  linarith [capTau_pos hδ s]

include hδ in
theorem capPhi_contDiff : ContDiff ℝ ∞ (capPhi δ) := by
  have hl : ContDiff ℝ ∞ (fun s => capLog (capTau δ s)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    exact (capLog_contDiffAt (by linarith [capTau_pos hδ s])).comp s
      (capTau_contDiff hδ).contDiffAt
  unfold capPhi
  exact (contDiff_id.add (hl.div_const 2)).sub contDiff_const

include hδ in
theorem capPhiD_contDiff : ContDiff ℝ ∞ (capPhiD δ) := by
  have hτ := capTau_contDiff hδ
  have h1 : ContDiff ℝ ∞ fun s => 1 / (capTau δ s + 1) :=
    contDiff_const.div (hτ.add contDiff_const) (capTau_add_one_ne hδ)
  have h2 : ContDiff ℝ ∞ fun s => capIntegrand (capTau δ s) := capIntegrand_contDiff.comp hτ
  unfold capPhiD capLogD
  exact contDiff_const.add (hτ.mul (h1.neg.sub h2))

include hδ in
theorem capPhiDD_contDiff : ContDiff ℝ ∞ (capPhiDD δ) := by
  have hτ := capTau_contDiff hδ
  have h1 : ContDiff ℝ ∞ fun s => 1 / (capTau δ s + 1) :=
    contDiff_const.div (hτ.add contDiff_const) (capTau_add_one_ne hδ)
  have h2 : ContDiff ℝ ∞ fun s => 1 / (capTau δ s + 1) ^ 2 :=
    contDiff_const.div ((hτ.add contDiff_const).pow 2) fun s => pow_ne_zero 2 (capTau_add_one_ne hδ s)
  have h3 : ContDiff ℝ ∞ fun s => capIntegrand (capTau δ s) := capIntegrand_contDiff.comp hτ
  have hD : ContDiff ℝ ∞ capIntegrandDeriv := by
    rw [capIntegrandDeriv_eq_deriv]
    exact (contDiff_infty_iff_deriv.1 capIntegrand_contDiff).2
  have h4 : ContDiff ℝ ∞ fun s => capIntegrandDeriv (capTau δ s) := hD.comp hτ
  unfold capPhiDD capLogDD capLogD
  exact (contDiff_const.mul hτ).mul ((hτ.mul (h2.sub h4)).add (h1.neg.sub h3))

include hδ in
theorem capModePotential_contDiff (ν μ : ℝ) :
    ContDiff ℝ ∞ (capModePotential ν μ (capPhi δ) (capPhiD δ) (capPhiDD δ)) := by
  unfold capModePotential
  exact (((contDiff_const.sub ((capPhiD_contDiff hδ).div_const 2)).pow 2).sub
    ((capPhiDD_contDiff hδ).div_const 2)).add
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (capPhi_contDiff hδ))))

/-- **Bootstrap**: a solution of `v' = w`, `w' = V v` with smooth `V` is smooth. -/
theorem contDiff_of_second_order {V v w : ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hv : ∀ s, HasDerivAt v (w s) s) (hw : ∀ s, HasDerivAt w (V s * v s) s) :
    ContDiff ℝ ∞ v := by
  have hdv : deriv v = w := funext fun s => (hv s).deriv
  have hdw : deriv w = fun s => V s * v s := funext fun s => (hw s).deriv
  have key : ∀ k : ℕ, ContDiff ℝ k v ∧ ContDiff ℝ k w := by
    intro k
    induction k with
    | zero =>
      exact ⟨contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hv s).continuousAt),
        contDiff_zero.2 (continuous_iff_continuousAt.2 fun s => (hw s).continuousAt)⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiff_succ_iff_deriv]
        exact ⟨fun s => (hv s).differentiableAt, by simp, hdv ▸ ih.2⟩
      · rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
          contDiff_succ_iff_deriv]
        exact ⟨fun s => (hw s).differentiableAt, by simp,
          hdw ▸ (hV.of_le (by exact_mod_cast le_top)).mul ih.1⟩
  exact contDiff_infty.2 fun k => (key k).1

include hδ in
theorem capConjV_contDiff {μ : ℝ} (hμ : 0 ≤ μ) (n : ℤ) : ContDiff ℝ ∞ (capConjV hδ hμ n) := by
  obtain ⟨hv, hv', -, -, -⟩ := capConjV_spec hδ hμ n
  exact contDiff_of_second_order (capModePotential_contDiff hδ _ μ) hv hv'

include hδ in
/-- The constructed mode solutions are smooth. -/
theorem capModeU_contDiff {μ : ℝ} (hμ : 0 ≤ μ) (S : ℝ) (n : ℤ) :
    ContDiff ℝ ∞ ((capModeSolutions hδ hμ S).u n) := by
  change ContDiff ℝ ∞ (capUnconj δ (capConjV hδ hμ n))
  unfold capUnconj
  exact (Real.contDiff_exp.comp ((capPhi_contDiff hδ).div_const 2)).mul (capConjV_contDiff hδ hμ n)

end Smooth

/-! ### The energy of a cut-off mode solution -/

section Cutoff

/-- Pointwise: `dens(χu) ≤ ½K² e^{-φ}u² + 2 dens(u)` for `0 ≤ χ ≤ 1`, `|χ'| ≤ K`. -/
theorem capModeEnergyDensity_cutoff_le {ν μ K : ℝ} (hμ : 0 ≤ μ) {p u u' χ χ' : ℝ → ℝ} {s : ℝ}
    (h0 : 0 ≤ χ s) (h1 : χ s ≤ 1) (hK : |χ' s| ≤ K) :
    capModeEnergyDensity ν μ p (fun s => χ s * u s) (fun s => χ' s * u s + χ s * u' s) s ≤
      1 / 2 * K ^ 2 * (Real.exp (-p s) * u s ^ 2) + 2 * capModeEnergyDensity ν μ p u u' s := by
  unfold capModeEnergyDensity
  have hE := Real.exp_pos (-p s)
  have hE' := Real.exp_pos (p s)
  have hx : (χ' s * u s) ^ 2 ≤ K ^ 2 * u s ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hK 2)
      (sq_nonneg _)
  have hy : (χ s * (u' s - ν * u s)) ^ 2 ≤ (u' s - ν * u s) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hm : χ s ^ 2 * u s ^ 2 ≤ u s ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
  have hsq : (χ' s * u s + χ s * u' s - ν * (χ s * u s)) ^ 2 ≤
      2 * (χ' s * u s) ^ 2 + 2 * (χ s * (u' s - ν * u s)) ^ 2 := by
    nlinarith [sq_nonneg (χ' s * u s - χ s * (u' s - ν * u s))]
  have e1 : 1 / 4 * Real.exp (-p s) * (χ' s * u s + χ s * u' s - ν * (χ s * u s)) ^ 2 ≤
      1 / 2 * K ^ 2 * (Real.exp (-p s) * u s ^ 2) +
        2 * (1 / 4 * Real.exp (-p s) * (u' s - ν * u s) ^ 2) := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 1 / 4 * Real.exp (-p s))
    nlinarith
  have e2 : μ * Real.exp (p s) * (χ s * u s) ^ 2 ≤ 2 * (μ * Real.exp (p s) * u s ^ 2) := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ μ * Real.exp (p s))
    nlinarith [mul_nonneg (mul_nonneg hμ hE'.le) (sq_nonneg (u s))]
  linarith

/-- **The energy of a cut-off mode solution** on `[a, S]`, `χ = 1` on `[b, S]`. -/
theorem cutoff_energy_le {ν μ a b S K : ℝ} (hμ : 0 ≤ μ) (hab : a ≤ b) (hbS : b ≤ S)
    {p p' u u' χ χ' : ℝ → ℝ}
    (hp : ∀ s ∈ Icc a S, HasDerivAt p (p' s) s) (hu : ∀ s ∈ Icc a S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Icc a S, HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s)
    (hχ : Continuous χ) (hχ' : Continuous χ')
    (hχ1 : ∀ s ∈ Icc b S, χ s = 1 ∧ χ' s = 0)
    (hχb : ∀ s ∈ Icc a b, 0 ≤ χ s ∧ χ s ≤ 1 ∧ |χ' s| ≤ K) :
    ∫ s in a..S, capModeEnergyDensity ν μ p (fun s => χ s * u s)
        (fun s => χ' s * u s + χ s * u' s) s ≤
      (capModeBoundary ν p u u' S - capModeBoundary ν p u u' b) +
        2 * (capModeBoundary ν p u u' b - capModeBoundary ν p u u' a) +
        1 / 2 * K ^ 2 * ∫ s in a..b, Real.exp (-p s) * u s ^ 2 := by
  have sub1 : Icc a b ⊆ Icc a S := Icc_subset_Icc le_rfl hbS
  have sub2 : Icc b S ⊆ Icc a S := Icc_subset_Icc hab le_rfl
  have cp : ContinuousOn p (Icc a S) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (Icc a S) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have cu' : ContinuousOn u' (Icc a S) := fun s hs => (hu' s hs).continuousAt.continuousWithinAt
  have cχu : ContinuousOn (fun s => χ s * u s) (Icc a S) := hχ.continuousOn.mul cu
  have cχu' : ContinuousOn (fun s => χ' s * u s + χ s * u' s) (Icc a S) :=
    (hχ'.continuousOn.mul cu).add (hχ.continuousOn.mul cu')
  have cD := continuousOn_capModeEnergyDensity (ν := ν) (μ := μ) cp cχu cχu'
  have cDu := continuousOn_capModeEnergyDensity (ν := ν) (μ := μ) cp cu cu'
  have cE : ContinuousOn (fun s => Real.exp (-p s) * u s ^ 2) (Icc a S) :=
    cp.neg.rexp.mul (cu.pow 2)
  rw [← integral_add_adjacent_intervals ((cD.mono sub1).intervalIntegrable_of_Icc hab)
    ((cD.mono sub2).intervalIntegrable_of_Icc hbS)]
  have hR : ∫ s in b..S, capModeEnergyDensity ν μ p (fun s => χ s * u s)
      (fun s => χ' s * u s + χ s * u' s) s =
      capModeBoundary ν p u u' S - capModeBoundary ν p u u' b := by
    rw [← capMode_energy_eq hbS (fun s hs => hp s (sub2 hs)) (fun s hs => hu s (sub2 hs))
      (fun s hs => hu' s (sub2 hs))]
    refine integral_congr fun s hs => ?_
    rw [uIcc_of_le hbS] at hs
    obtain ⟨e1, e2⟩ := hχ1 s hs
    simp only [capModeEnergyDensity, e1, e2]
    ring
  have hL : ∫ s in a..b, capModeEnergyDensity ν μ p (fun s => χ s * u s)
      (fun s => χ' s * u s + χ s * u' s) s ≤
      ∫ s in a..b, (1 / 2 * K ^ 2 * (Real.exp (-p s) * u s ^ 2) +
        2 * capModeEnergyDensity ν μ p u u' s) := by
    refine integral_mono_on hab ((cD.mono sub1).intervalIntegrable_of_Icc hab)
      (((continuousOn_const.mul (cE.mono sub1)).add
        (continuousOn_const.mul (cDu.mono sub1))).intervalIntegrable_of_Icc hab) fun s hs => ?_
    obtain ⟨h0, h1, hK⟩ := hχb s hs
    exact capModeEnergyDensity_cutoff_le hμ h0 h1 hK
  have hL' : ∫ s in a..b, (1 / 2 * K ^ 2 * (Real.exp (-p s) * u s ^ 2) +
        2 * capModeEnergyDensity ν μ p u u' s) =
      1 / 2 * K ^ 2 * (∫ s in a..b, Real.exp (-p s) * u s ^ 2) +
        2 * (capModeBoundary ν p u u' b - capModeBoundary ν p u u' a) := by
    rw [intervalIntegral.integral_add (f := fun s => 1 / 2 * K ^ 2 * (Real.exp (-p s) * u s ^ 2))
      (g := fun s => 2 * capModeEnergyDensity ν μ p u u' s)
      ((continuousOn_const.mul (cE.mono sub1)).intervalIntegrable_of_Icc hab)
      ((continuousOn_const.mul (cDu.mono sub1)).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      capMode_energy_eq hab (fun s hs => hp s (sub1 hs)) (fun s hs => hu s (sub1 hs))
        (fun s hs => hu' s (sub1 hs))]
  rw [hR]
  linarith

/-- The derivative of the smooth transition is bounded. -/
theorem exists_deriv_smoothTransition_le : ∃ K, 0 ≤ K ∧ ∀ x, |deriv Real.smoothTransition x| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hsupp : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
    rcases lt_or_ge x 0 with h | h
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [hev.deriv_eq]; simp
    · have h1 : 1 < x := by
        by_contra h'
        exact hx ⟨h, le_of_not_gt h'⟩
      have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h1] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [hev.deriv_eq]; simp
  obtain ⟨K, hK⟩ := hc.bounded_above_of_compact_support hsupp
  exact ⟨K, (norm_nonneg _).trans (hK 0), fun x => by simpa using hK x⟩

/-- The cut-off `χ(s) = smoothTransition((s − a)/L)`. -/
def tipCutoff (a L : ℝ) (s : ℝ) : ℝ := Real.smoothTransition ((s - a) / L)

theorem tipCutoff_contDiff (a L : ℝ) : ContDiff ℝ ∞ (tipCutoff a L) := by
  unfold tipCutoff
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const L)

theorem tipCutoff_hasDerivAt (a L s : ℝ) :
    HasDerivAt (tipCutoff a L) (deriv Real.smoothTransition ((s - a) / L) / L) s := by
  have h1 : HasDerivAt (fun s => (s - a) / L) (1 / L) s :=
    ((hasDerivAt_id s).sub_const a).div_const L
  have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero ((s - a) / L)
  have := h2.hasDerivAt.comp s h1
  unfold tipCutoff
  convert this using 1
  ring

theorem tipCutoff_zero {a L s : ℝ} (hL : 0 < L) (hs : s ≤ a) : tipCutoff a L s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le)

theorem tipCutoff_one {a L s : ℝ} (hL : 0 < L) (hs : a + L ≤ s) : tipCutoff a L s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hL]; linarith)

theorem tipCutoff_deriv_zero {a L s : ℝ} (hL : 0 < L) (hs : a + L ≤ s) :
    deriv Real.smoothTransition ((s - a) / L) / L = 0 := by
  have h1 : 1 ≤ (s - a) / L := by rw [le_div_iff₀ hL]; linarith
  rcases h1.lt_or_eq with h1 | h1
  · have hev : Real.smoothTransition =ᶠ[𝓝 ((s - a) / L)] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.deriv_eq]; simp
  · -- at the boundary point the derivative vanishes too (minimum of `1 - smoothTransition`)
    have hmax : IsLocalMax Real.smoothTransition ((s - a) / L) :=
      Filter.Eventually.of_forall fun y => by
        rw [← h1, Real.smoothTransition.one_of_one_le le_rfl]
        exact Real.smoothTransition.le_one y
    rw [hmax.deriv_eq_zero]; simp

end Cutoff

/-! ### The cut-off mode solutions of finitely many modes -/

section Family

variable {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ)

include hδ in
theorem conjV_bounded (n : ℤ) (S : ℝ) : ∃ M, 0 ≤ M ∧ ∀ s ≤ S, |capConjV hδ hμ n s| ≤ M := by
  obtain ⟨hv, -, -, -, -⟩ := capConjV_spec hδ hμ n
  have hcont : Continuous (capConjV hδ hμ n) :=
    continuous_iff_continuousAt.2 fun s => (hv s).continuousAt
  obtain ⟨s₁, hs₁⟩ := eventually_atBot.1 (conjV_eventually hδ hμ n)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s₁) (b := S)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨|M| + 2, by positivity, fun s hs => ?_⟩
  rcases le_or_gt s s₁ with h | h
  · have := hs₁ s h
    rw [abs_le]; constructor <;> linarith [abs_nonneg M]
  · have := hM s ⟨h.le, hs⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]

/-- `e^{-φ} u² = v²` for the constructed solutions. -/
theorem exp_neg_mul_capUnconj_sq (v : ℝ → ℝ) (s : ℝ) :
    Real.exp (-capPhi δ s) * capUnconj δ v s ^ 2 = v s ^ 2 := by
  have he : Real.exp (-capPhi δ s) * Real.exp (capPhi δ s / 2) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; simp
  rw [capUnconj, mul_pow]
  linear_combination (v s ^ 2) * he

include hδ in
/-- **Cut-off mode solutions of finitely many modes with energy close to the DtN energy.** For
every finite set `F` of modes, every cut `S` and `ε > 0` there are `a < b ≤ S − 1` and the smooth
cut-off `χ = tipCutoff a (b − a)` (`χ = 0` on `(−∞, a]`, `χ = 1` on `[b, ∞)`) such that for all
`n ∈ F` the energy of `χ uₙ` on `[a, S]` is at most `B_n(S) + ε`. -/
theorem exists_tipCutoff_family (S : ℝ) (F : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a L : ℝ, 0 < L ∧ a + L ≤ S ∧ ∀ n ∈ F,
      ∫ s in a..S, capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi δ)
          (fun s => tipCutoff a L s * (capModeSolutions hδ hμ S).u n s)
          (fun s => deriv Real.smoothTransition ((s - a) / L) / L *
              (capModeSolutions hδ hμ S).u n s +
            tipCutoff a L s * (capModeSolutions hδ hμ S).u' n s) s ≤
        capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ) ((capModeSolutions hδ hμ S).u n)
          ((capModeSolutions hδ hμ S).u' n) S + ε := by
  classical
  obtain ⟨K₀, hK₀, hK⟩ := exists_deriv_smoothTransition_le
  choose M hM0 hM using fun n => conjV_bounded hδ hμ n S
  set Mt : ℝ := ∑ n ∈ F, M n
  have hMt : ∀ n ∈ F, M n ≤ Mt := fun n hn =>
    Finset.single_le_sum (fun i _ => hM0 i) hn
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => hM0 i
  set L : ℝ := 1 + K₀ ^ 2 * Mt ^ 2 / ε
  have hL1 : 1 ≤ L := by
    have : 0 ≤ K₀ ^ 2 * Mt ^ 2 / ε := by positivity
    simp only [L]; linarith
  have hL : 0 < L := by linarith
  set B := fun n : ℤ => capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ)
    ((capModeSolutions hδ hμ S).u n) ((capModeSolutions hδ hμ S).u' n)
  have hB : ∀ n, Tendsto (B n) atBot (𝓝 0) := fun n => capModeSolutions_boundary_tendsto hδ hμ S n
  have hB' : ∀ n, Tendsto (fun a => B n (a + L)) atBot (𝓝 0) := fun n =>
    (hB n).comp (tendsto_atBot_add_const_right _ L tendsto_id)
  have hev : ∀ᶠ a in atBot, a + L ≤ S ∧ ∀ n ∈ F, |B n a| ≤ ε / 8 ∧ |B n (a + L)| ≤ ε / 8 := by
    refine ((eventually_le_atBot (S - L)).mono fun a h => (by linarith : a + L ≤ S)).and ?_
    · rw [eventually_all_finset]
      intro n _
      have h1 := (hB n).eventually (Icc_mem_nhds (by linarith : -(ε / 8) < 0)
        (by linarith : (0 : ℝ) < ε / 8))
      have h2 := (hB' n).eventually (Icc_mem_nhds (by linarith : -(ε / 8) < 0)
        (by linarith : (0 : ℝ) < ε / 8))
      filter_upwards [h1, h2] with a ha1 ha2
      exact ⟨abs_le.2 ⟨ha1.1, ha1.2⟩, abs_le.2 ⟨ha2.1, ha2.2⟩⟩
  obtain ⟨a, haS, haB⟩ := hev.exists
  · refine ⟨a, L, hL, by linarith, fun n hn => ?_⟩
    obtain ⟨hBa, hBb⟩ := haB n hn
    set u := (capModeSolutions hδ hμ S).u n
    set u' := (capModeSolutions hδ hμ S).u' n
    have hsub : Icc a S ⊆ Iic S := Icc_subset_Iic_self
    have hcut := cutoff_energy_le (ν := (n : ℝ) + 1 / 2) (K := K₀ / L)
      (χ := tipCutoff a L) (χ' := fun s => deriv Real.smoothTransition ((s - a) / L) / L) hμ
      (by linarith : a ≤ a + L) (by linarith : a + L ≤ S)
      (fun s _ => capPhi_hasDerivAt hδ s)
      (fun s hs => (capModeSolutions hδ hμ S).hu n s (hsub hs))
      (fun s hs => (capModeSolutions hδ hμ S).hu' n s (hsub hs))
      (tipCutoff_contDiff a L).continuous
      (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        ((continuous_id.sub continuous_const).div_const L) |>.div_const L)
      (fun s hs => ⟨tipCutoff_one hL hs.1, tipCutoff_deriv_zero hL hs.1⟩)
      (fun s _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _, by
        rw [abs_div, abs_of_pos hL]; exact div_le_div_of_nonneg_right (hK _) hL.le⟩)
    -- the cut-off term
    have hv2 : ∫ s in a..a + L, Real.exp (-capPhi δ s) * u s ^ 2 ≤ Mt ^ 2 * L := by
      have hb : ∀ s ∈ Icc a (a + L), Real.exp (-capPhi δ s) * u s ^ 2 ≤ Mt ^ 2 := by
        intro s hs
        change Real.exp (-capPhi δ s) * capUnconj δ (capConjV hδ hμ n) s ^ 2 ≤ _
        rw [exp_neg_mul_capUnconj_sq]
        have h1 := hM n s (by linarith [hs.2])
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans (hMt n hn)) 2
      have := integral_mono_on (by linarith : a ≤ a + L)
        ((((capPhi_continuous hδ).neg.rexp).mul
          ((capModeU_contDiff hδ hμ S n).continuous.pow 2)).intervalIntegrable _ _)
        (intervalIntegral.intervalIntegrable_const (μ := volume)) hb
      simp only [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at this
      rw [mul_comm]; exact this
    have hterm : 1 / 2 * (K₀ / L) ^ 2 * ∫ s in a..a + L, Real.exp (-capPhi δ s) * u s ^ 2 ≤
        ε / 2 := by
      have h0 : 0 ≤ 1 / 2 * (K₀ / L) ^ 2 := by positivity
      calc 1 / 2 * (K₀ / L) ^ 2 * ∫ s in a..a + L, Real.exp (-capPhi δ s) * u s ^ 2
          ≤ 1 / 2 * (K₀ / L) ^ 2 * (Mt ^ 2 * L) := mul_le_mul_of_nonneg_left hv2 h0
        _ = 1 / 2 * (K₀ ^ 2 * Mt ^ 2) / L := by field_simp
        _ ≤ ε / 2 := by
          rw [div_le_iff₀ hL]
          have : K₀ ^ 2 * Mt ^ 2 ≤ ε * L := by
            simp only [L]
            rw [mul_add, mul_one, mul_div_cancel₀ _ hε.ne']
            linarith
          nlinarith
    rw [abs_le] at hBa hBb
    linarith [hcut]

end Family

end ArithCoh.Jorgenson.Gluing.CappedInputs
