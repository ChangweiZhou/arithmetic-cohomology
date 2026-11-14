module

public import RequestProject.Jorgenson.Gluing.CappedInputsLower

/-!
# Capped inputs, part 5: attainment for the cap-pair DtN identification (T6)

For a cut `√2 δ < r`, a finite set `F` of modes, prescribed trace coordinates `y` supported in
`F` and `ε > 0` (`chart_upper`) there is a smooth chart function `g` with `γ_r(g) = y` and

  `∫_{|z|<r} (wq |∂̄g|² + μ wm |g|²) ≤ 2π Σ_{n∈F} capDiskEntry(cutDtN) n |yₙ|² + ε`:

`g = Σ_{n∈F} cₙ χ(log|z|) |z|^{-1/2} uₙ(log|z|) (z/|z|)ⁿ` with the decaying cap mode solutions
`uₙ` (`capModeSolutions`) and the long tip cut-off `χ` of `exists_tipCutoff_family`
(`capModeSection`, smooth on `ℂ` since it vanishes near `0`: `capModeSection_contDiff`); its
Fourier modes are `cₙ χ e^{-s/2} uₙ` (`cm_capModeSection`, orthogonality
`fourierCoeffOn_exp_mode`), so its disk energy is `2π Σ |cₙ|² ∫ (energy of χuₙ)`.
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar dbarCoefficient)

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedInputs

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Orthogonality of the Fourier modes on `[-π, π]` -/

theorem fchar_mul_exp (n m : ℤ) (θ : ℝ) :
    fchar m θ * Complex.exp (n * (θ * Complex.I)) =
      Complex.exp (((n - m : ℤ) : ℂ) * (θ * Complex.I)) := by
  rw [fchar_eq, ← Complex.exp_add]
  congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  push_cast
  field_simp
  norm_num
  ring

theorem fourierCoeffOn_exp_mode (n m : ℤ) :
    fourierCoeffOn neg_pi_lt_pi (fun θ : ℝ => Complex.exp (n * (θ * Complex.I))) m =
      if n = m then 1 else 0 := by
  rw [fourierCoeffOn_eq]
  simp only [smul_eq_mul, fchar_mul_exp]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  split_ifs with h
  · subst h
    simp only [sub_self, Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const]
    rw [Complex.real_smul]
    push_cast
    field_simp
    simp
  · have hk : ((n - m : ℤ) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr h)) Complex.I_ne_zero
    have e : ∀ θ : ℝ, Complex.exp (((n - m : ℤ) : ℂ) * (θ * Complex.I)) =
        Complex.exp ((((n - m : ℤ) : ℂ) * Complex.I) * θ) := fun θ => by ring_nf
    simp only [e]
    rw [integral_exp_mul_complex hk]
    have hper : Complex.exp ((((n - m : ℤ) : ℂ) * Complex.I) * π) =
        Complex.exp ((((n - m : ℤ) : ℂ) * Complex.I) * (-π : ℝ)) := by
      have h2 := Complex.exp_int_mul_two_pi_mul_I (n - m)
      rw [show (((n - m : ℤ) : ℂ) * Complex.I) * π =
        (((n - m : ℤ) : ℂ) * Complex.I) * (-π : ℝ) + ((n - m : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast; ring, Complex.exp_add, h2, mul_one]
    rw [hper, sub_self, zero_div, smul_zero]

theorem continuous_exp_mode (n : ℤ) :
    Continuous fun θ : ℝ => Complex.exp (n * (θ * Complex.I)) := by fun_prop

theorem fourierCoeffOn_sum_exp (F : Finset ℤ) (a : ℤ → ℂ) (m : ℤ) :
    fourierCoeffOn neg_pi_lt_pi
        (fun θ : ℝ => ∑ n ∈ F, a n * Complex.exp (n * (θ * Complex.I))) m =
      if m ∈ F then a m else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [fourierCoeffOn_zero_fun]
  | insert k F hk ih =>
    simp only [Finset.sum_insert hk]
    rw [fourierCoeffOn_add' (k₁ := fun θ : ℝ => a k * Complex.exp (k * (θ * Complex.I)))
      (k₂ := fun θ : ℝ => ∑ n ∈ F, a n * Complex.exp (n * (θ * Complex.I)))
      (continuous_const.mul (continuous_exp_mode k))
      (continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_exp_mode n)),
      fourierCoeffOn_const_mul', fourierCoeffOn_exp_mode, ih]
    by_cases hm : m = k
    · subst hm; simp [hk]
    · simp [hm, Ne.symm hm, Finset.mem_insert]

/-! ### The mode sections -/

section Section

/-- The unit vector `z/|z|`. -/
def unitDir (z : ℂ) : ℂ := z * ((‖z‖⁻¹ : ℝ) : ℂ)

/-- The angular character `(z/|z|)ⁿ` (`n ∈ ℤ`), as a product of nonnegative powers. -/
def modeChar (n : ℤ) (z : ℂ) : ℂ :=
  unitDir z ^ n.toNat * (starRingEnd ℂ) (unitDir z) ^ (-n).toNat

theorem unitDir_cyl (s θ : ℝ) : unitDir (cyl s θ) = Complex.exp (θ * Complex.I) := by
  rw [unitDir, norm_cyl, cyl]
  have : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos s).ne'
  push_cast
  field_simp

theorem modeChar_cyl (n : ℤ) (s θ : ℝ) :
    modeChar n (cyl s θ) = Complex.exp (n * (θ * Complex.I)) := by
  rw [modeChar, unitDir_cyl, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have h := Int.toNat_sub_toNat_neg n
  have h' : ((n.toNat : ℤ) : ℂ) - (((-n).toNat : ℤ) : ℂ) = (n : ℂ) := by
    rw [← Int.cast_sub, h]
  push_cast at h' ⊢
  rw [← h']
  ring

theorem modeChar_contDiffAt (n : ℤ) {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (modeChar n) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖⁻¹) z :=
    (contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)
  have hu : ContDiffAt ℝ ∞ unitDir z :=
    contDiffAt_id.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hn)
  have hc : ContDiffAt ℝ ∞ (fun w => (starRingEnd ℂ) (unitDir w)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z hu
  exact (hu.pow _).mul (hc.pow _)

/-- **The mode section** `Σ_{n∈F} cₙ Ψₙ(log|z|) (z/|z|)ⁿ` (and `0` at `z = 0`). -/
def capModeSection (F : Finset ℤ) (c : ℤ → ℂ) (Ψ : ℤ → ℝ → ℝ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else ∑ n ∈ F, c n * (Ψ n (Real.log ‖z‖) : ℂ) * modeChar n z

theorem capModeSection_cyl (F : Finset ℤ) (c : ℤ → ℂ) (Ψ : ℤ → ℝ → ℝ) (s θ : ℝ) :
    capModeSection F c Ψ (cyl s θ) =
      ∑ n ∈ F, (c n * (Ψ n s : ℂ)) * Complex.exp (n * (θ * Complex.I)) := by
  rw [capModeSection, if_neg (cyl_ne_zero s θ), norm_cyl, Real.log_exp]
  simp only [modeChar_cyl]

theorem cm_capModeSection (F : Finset ℤ) (c : ℤ → ℂ) (Ψ : ℤ → ℝ → ℝ) (m : ℤ) (s : ℝ) :
    cm (capModeSection F c Ψ) m s = if m ∈ F then c m * (Ψ m s : ℂ) else 0 := by
  rw [cm]
  simp only [capModeSection_cyl]
  exact fourierCoeffOn_sum_exp F _ m

/-- **The mode section is smooth** if every `Ψₙ` is smooth and vanishes on `(−∞, a]`. -/
theorem capModeSection_contDiff (F : Finset ℤ) (c : ℤ → ℂ) {Ψ : ℤ → ℝ → ℝ}
    (hΨ : ∀ n, ContDiff ℝ ∞ (Ψ n)) {a : ℝ} (hΨ0 : ∀ n, ∀ s ≤ a, Ψ n s = 0) :
    ContDiff ℝ ∞ (capModeSection F c Ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (Real.exp_pos a)] with w hw
    rw [capModeSection]
    split_ifs with h0
    · rfl
    · refine Finset.sum_eq_zero fun n _ => ?_
      have hw' : ‖w‖ < Real.exp a := by simpa using hw
      have hl : Real.log ‖w‖ ≤ a :=
        ((Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)).2 hw').le
      rw [hΨ0 n _ hl]; simp
  · have hev : capModeSection F c Ψ =ᶠ[𝓝 z]
        fun w => ∑ n ∈ F, c n * (Ψ n (Real.log ‖w‖) : ℂ) * modeChar n w := by
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      rw [capModeSection, if_neg hw]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    refine ContDiffAt.sum fun n _ => ?_
    have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.mpr hz)).comp z (contDiffAt_norm ℝ hz)
    have hΨz : ContDiffAt ℝ ∞ (fun w : ℂ => (Ψ n (Real.log ‖w‖) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z ((hΨ n).contDiffAt.comp z hlog)
    exact (contDiffAt_const.mul hΨz).mul (modeChar_contDiffAt n hz)

end Section

/-! ### The cut-off at the tip -/

theorem tipCutoff_zero_le {a L s : ℝ} (hL : 0 < L) (hs : s ≤ a) :
    tipCutoff a L s = 0 ∧ deriv Real.smoothTransition ((s - a) / L) / L = 0 := by
  have hx : (s - a) / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  refine ⟨tipCutoff_zero hL hs, ?_⟩
  have hmin : IsLocalMin Real.smoothTransition ((s - a) / L) :=
    Filter.Eventually.of_forall fun y => by
      rw [Real.smoothTransition.zero_of_nonpos hx]
      exact Real.smoothTransition.nonneg y
  rw [hmin.deriv_eq_zero]; simp

/-! ### One chart -/

section Chart

variable {L μ r : ℝ}

/-- The cut-off mode profile `Ψ(s) = χ(s) e^{-s/2} u(s)`. -/
def tipProfile (χ u : ℝ → ℝ) (s : ℝ) : ℝ := χ s * Real.exp (-(s / 2)) * u s

theorem exp_half_mul_tipProfile (χ u : ℝ → ℝ) (s : ℝ) :
    Real.exp (s / 2) * tipProfile χ u s = χ s * u s := by
  rw [tipProfile]
  have : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
  linear_combination (χ s * u s) * this

theorem norm_ofReal_mul_sq (c : ℂ) (x : ℝ) : ‖c * (x : ℂ)‖ ^ 2 = ‖c‖ ^ 2 * x ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The modewise density of a mode section is `|cₙ|²` times the cap mode density of the
cut-off solution (`n ∈ F`) and `0` (`n ∉ F`). -/
theorem cylDens_capModeSection (F : Finset ℤ) (c : ℤ → ℂ) {χ χ' u u' : ℤ → ℝ → ℝ}
    (hΨ : ∀ n, ContDiff ℝ ∞ (tipProfile (χ n) (u n))) {a : ℝ}
    (hΨ0 : ∀ n, ∀ s ≤ a, tipProfile (χ n) (u n) s = 0)
    (hd : ∀ n s, HasDerivAt (fun s => χ n s * u n s) (χ' n s * u n s + χ n s * u' n s) s)
    (n : ℤ) (s : ℝ) :
    cylDens L μ (capModeSection F c fun n => tipProfile (χ n) (u n)) n s =
      if n ∈ F then ‖c n‖ ^ 2 * capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
        (fun s => χ n s * u n s) (fun s => χ' n s * u n s + χ n s * u' n s) s else 0 := by
  set g := capModeSection F c fun n => tipProfile (χ n) (u n)
  have hg : ContDiff ℝ 1 g :=
    (capModeSection_contDiff F c hΨ hΨ0).of_le (by exact_mod_cast le_top)
  have hcm := cm_capModeSection F c (fun n => tipProfile (χ n) (u n)) n
  split_ifs with hn
  · have hG : ∀ s, (Real.exp (s / 2) : ℂ) * cm g n s = c n * ((χ n s * u n s : ℝ) : ℂ) := by
      intro s
      rw [hcm, if_pos hn, ← exp_half_mul_tipProfile]
      push_cast; ring
    have hG' : (Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s) =
        c n * ((χ' n s * u n s + χ n s * u' n s : ℝ) : ℂ) := by
      have h1 := hasDerivAt_cmG hg n s
      have h2 : HasDerivAt (fun s => c n * ((χ n s * u n s : ℝ) : ℂ))
          (c n * ((χ' n s * u n s + χ n s * u' n s : ℝ) : ℂ)) s :=
        ((hd n s).ofReal_comp).const_mul (c n)
      rw [show (fun s => (Real.exp (s / 2) : ℂ) * cm g n s) =
        fun s => c n * ((χ n s * u n s : ℝ) : ℂ) from funext hG] at h1
      exact h1.unique h2
    rw [cylDens_eq, hG', hG s]
    simp only [capModeEnergyDensity]
    rw [show c n * ((χ' n s * u n s + χ n s * u' n s : ℝ) : ℂ) -
        (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * (c n * ((χ n s * u n s : ℝ) : ℂ)) =
        c n * ((χ' n s * u n s + χ n s * u' n s - ((n : ℝ) + 1 / 2) * (χ n s * u n s) : ℝ) : ℂ) by
      push_cast; ring, norm_ofReal_mul_sq, norm_ofReal_mul_sq]
    ring
  · have h0 : ∀ s, cm g n s = 0 := fun s => by rw [hcm, if_neg hn]
    have hD : cmD g n s = 0 := by
      have h1 := hasDerivAt_cm hg n s
      rw [show cm g n = fun _ => 0 from funext h0] at h1
      exact h1.unique (hasDerivAt_const s 0)
    simp [cylDens, h0, hD]

end Chart

/-! ### Attainment on one chart -/

section Attain

variable {L μ r : ℝ}

/-- **Attainment up to `ε` on one chart.** -/
theorem chart_upper (hμ : 0 < μ) (hr : Real.sqrt 2 * capRadius L < r) (F : Finset ℤ)
    (y : ℤ → ℂ) (hy : ∀ n ∉ F, y n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, ∃ _ : ContDiff ℝ ∞ g, (∀ n, capCoord r g n = y n) ∧
      ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z ≤
        2 * π * ∑ n ∈ F, capDiskEntry
          (capModeSolutions (capRadius_pos L) hμ.le (Real.log r)).cutDtN n * ‖y n‖ ^ 2 + ε := by
  classical
  set δ := capRadius L
  have hδ : 0 < δ := capRadius_pos L
  have hr0 : 0 < r := (sqrt_two_mul_capRadius_pos L).trans hr
  set S := Real.log r
  set C := capModeSolutions hδ hμ.le S
  have hpS : capPhi δ S = 0 := capPhi_cyl hδ (capTau_log_ge hr)
  have hu : ∀ n s, HasDerivAt (C.u n) (C.u' n s) s := fun n s =>
    capUnconj_hasDerivAt hδ ((capConjV_spec hδ hμ.le n).1 s)
  have hu'c : ∀ n, Continuous (C.u' n) := fun n =>
    continuous_iff_continuousAt.2 fun s =>
      (capUnconjD_hasDerivAt hδ ((capConjV_spec hδ hμ.le n).1 s)
        ((capConjV_spec hδ hμ.le n).2.1 s)).continuousAt
  set w : ℤ → ℝ := fun n => traceWeight ((n : ℝ) + 1 / 2)
  have hw : ∀ n, 0 < w n := fun n => traceWeight_pos _
  set c : ℤ → ℂ := fun n => y n / ((Real.sqrt (w n) * C.u n S : ℝ) : ℂ)
  set Kc : ℝ := ∑ n ∈ F, ‖c n‖ ^ 2
  have hKc : 0 ≤ Kc := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hpi : 0 < 2 * π := by positivity
  set ε' : ℝ := ε / (2 * π * (1 + Kc))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨a, L', hL', haS, hbound⟩ := exists_tipCutoff_family hδ hμ.le S F hε'
  set χ : ℝ → ℝ := tipCutoff a L'
  set χ' : ℝ → ℝ := fun s => deriv Real.smoothTransition ((s - a) / L') / L'
  have hχ' : Continuous χ' :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_id.sub continuous_const).div_const L')).div_const L'
  have hΨ : ∀ n, ContDiff ℝ ∞ (tipProfile χ (C.u n)) := fun n =>
    ((tipCutoff_contDiff a L').mul (Real.contDiff_exp.comp (contDiff_id.div_const 2).neg)).mul
      (capModeU_contDiff hδ hμ.le S n)
  have hΨ0 : ∀ n, ∀ s ≤ a, tipProfile χ (C.u n) s = 0 := fun n s hs => by
    simp [tipProfile, χ, (tipCutoff_zero_le hL' hs).1]
  have hd : ∀ n s, HasDerivAt (fun s => χ s * C.u n s) (χ' s * C.u n s + χ s * C.u' n s) s :=
    fun n s => (tipCutoff_hasDerivAt a L' s).mul (hu n s)
  set g := capModeSection F c fun n => tipProfile χ (C.u n)
  have hgs : ContDiff ℝ ∞ g := capModeSection_contDiff F c hΨ hΨ0
  have hg : ContDiff ℝ 1 g := hgs.of_le (by exact_mod_cast le_top)
  refine ⟨g, hgs, fun m => ?_, ?_⟩
  · -- the trace
    rw [capCoord, show circleCoeff r g m = cm g m S from rfl,
      cm_capModeSection F c (fun n => tipProfile χ (C.u n)) m S]
    split_ifs with hm
    · have hχS : χ S = 1 := tipCutoff_one hL' haS
      have huS : C.u m S ≠ 0 := C.hS m
      have hsq : Real.sqrt (w m) ≠ 0 := (Real.sqrt_pos.2 (hw m)).ne'
      have hrS : r ^ (1 / 2 : ℝ) = Real.exp (S / 2) := by
        rw [Real.rpow_def_of_pos hr0]; congr 1; simp only [S]; ring
      have he : Real.exp (S / 2) * Real.exp (-(S / 2)) = 1 := by rw [← Real.exp_add]; simp
      have hreal : capFactor r m * tipProfile χ (C.u m) S = Real.sqrt (w m) * C.u m S := by
        simp only [capFactor, tipProfile, hχS, hrS]
        calc Real.sqrt (traceWeight ((m : ℝ) + 1 / 2)) * Real.exp (S / 2) *
              (1 * Real.exp (-(S / 2)) * C.u m S) =
            Real.sqrt (w m) * C.u m S * (Real.exp (S / 2) * Real.exp (-(S / 2))) := by
              simp only [w]; ring
          _ = _ := by rw [he, mul_one]
      rw [show ((capFactor r m : ℝ) : ℂ) * (c m * ((tipProfile χ (C.u m) S : ℝ) : ℂ)) =
          c m * ((capFactor r m * tipProfile χ (C.u m) S : ℝ) : ℂ) by push_cast; ring, hreal]
      simp only [c]
      exact div_mul_cancel₀ _ (by exact_mod_cast mul_ne_zero hsq huS)
    · rw [mul_zero, hy m hm]
  · -- the energy
    set D : ℤ → ℝ → ℝ := fun n => capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi δ)
      (fun s => χ s * C.u n s) (fun s => χ' s * C.u n s + χ s * C.u' n s)
    have hdens : ∀ n s, cylDens L μ g n s = if n ∈ F then ‖c n‖ ^ 2 * D n s else 0 :=
      fun n s => cylDens_capModeSection (L := L) (μ := μ) F c (χ := fun _ => χ)
        (χ' := fun _ => χ') (u := C.u) (u' := C.u') hΨ hΨ0 hd n s
    have hJ : ∀ s, (2 * π)⁻¹ * cylJ (capDiskDens L μ g) s = ∑ n ∈ F, ‖c n‖ ^ 2 * D n s := by
      intro s
      have h1 := hasSum_cylDens hg L μ s
      have h2 : HasSum (fun n => cylDens L μ g n s) (∑ n ∈ F, ‖c n‖ ^ 2 * D n s) := by
        have : HasSum (fun n => cylDens L μ g n s) (∑ n ∈ F, cylDens L μ g n s) :=
          hasSum_sum_of_ne_finset_zero fun n hn => by rw [hdens, if_neg hn]
        convert this using 1
        exact Finset.sum_congr rfl fun n hn => by rw [hdens, if_pos hn]
      exact h1.unique h2
    have hD0 : ∀ n, ∀ s ≤ a, D n s = 0 := by
      intro n s hs
      obtain ⟨h1, h2⟩ := tipCutoff_zero_le hL' hs
      simp only [D, capModeEnergyDensity, χ, χ', h1, h2]
      ring
    have hJ0 : ∀ s ≤ a, cylJ (capDiskDens L μ g) s = 0 := by
      intro s hs
      have := hJ s
      rw [Finset.sum_eq_zero fun n _ => by rw [hD0 n s hs, mul_zero]] at this
      have hpi' : (2 * π)⁻¹ ≠ 0 := inv_ne_zero hpi.ne'
      exact (mul_eq_zero.1 this).resolve_left hpi'
    have hΦ := continuous_capDiskDens (L := L) (μ := μ) hg
    have hDc : ∀ n, Continuous (D n) := fun n => by
      have hφ := capPhi_continuous hδ
      have h1 : Continuous fun s => χ s * C.u n s :=
        (tipCutoff_contDiff a L').continuous.mul (capModeU_contDiff hδ hμ.le S n).continuous
      have h2 : Continuous fun s => χ' s * C.u n s + χ s * C.u' n s :=
        (hχ'.mul (capModeU_contDiff hδ hμ.le S n).continuous).add
          ((tipCutoff_contDiff a L').continuous.mul (hu'c n))
      have hχc : Continuous χ := (tipCutoff_contDiff a L').continuous
      have hcu : Continuous (C.u n) := (capModeU_contDiff hδ hμ.le S n).continuous
      have hu'n := hu'c n
      show Continuous fun s => 1 / 4 * Real.exp (-capPhi δ s) *
          ((χ' s * C.u n s + χ s * C.u' n s) - ((n : ℝ) + 1 / 2) * (χ s * C.u n s)) ^ 2 +
        μ * Real.exp (capPhi δ s) * (χ s * C.u n s) ^ 2
      fun_prop
    have hint : ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z =
        2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s := by
      rw [integral_ball_eq hΦ hr0, ← integral_Iic_eq_integral_Iio,
        setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
          (fun s hs => hJ0 s (by
            by_contra h
            exact hs.2 ⟨lt_of_not_ge h, hs.1⟩)),
        ← intervalIntegral.integral_of_le (by linarith)]
      have e : ∀ s, cylJ (capDiskDens L μ g) s = 2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * D n s := by
        intro s
        rw [← hJ s]; field_simp
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
        (f := fun n s => ‖c n‖ ^ 2 * D n s)
        (fun n _ => (continuous_const.mul (hDc n)).intervalIntegrable _ _)]
      congr 1
      exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
    have hBS : ∀ n ∈ F, ‖c n‖ ^ 2 * capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ) (C.u n)
        (C.u' n) S = capDiskEntry C.cutDtN n * ‖y n‖ ^ 2 := by
      intro n _
      have huS : C.u n S ≠ 0 := C.hS n
      have hc : ‖c n‖ ^ 2 = ‖y n‖ ^ 2 / (w n * C.u n S ^ 2) := by
        simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, mul_pow,
          Real.sq_sqrt (hw n).le]
      rw [hc, capModeBoundary, hpS, neg_zero, Real.exp_zero, capDiskEntry,
        CapModeSolutions.cutDtN]
      simp only [w]
      have := traceWeight_pos ((n : ℝ) + 1 / 2)
      field_simp
    rw [hint]
    have hle : ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s ≤
        ∑ n ∈ F, capDiskEntry C.cutDtN n * ‖y n‖ ^ 2 + ε' * Kc := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      have hb := hbound n hn
      rw [← hBS n hn]
      have := sq_nonneg ‖c n‖
      nlinarith
    have hfin : 2 * π * (ε' * Kc) ≤ ε := by
      simp only [ε']
      rw [show 2 * π * (ε / (2 * π * (1 + Kc)) * Kc) = ε * (Kc / (1 + Kc)) by
        field_simp]
      have : Kc / (1 + Kc) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    calc 2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s
        ≤ 2 * π * (∑ n ∈ F, capDiskEntry C.cutDtN n * ‖y n‖ ^ 2 + ε' * Kc) :=
          mul_le_mul_of_nonneg_left hle hpi.le
      _ ≤ _ := by rw [mul_add]; linarith

end Attain

end ArithCoh.Jorgenson.Gluing.CappedInputs
