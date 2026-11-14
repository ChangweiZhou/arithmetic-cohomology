module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0Loop

/-!
# The spin quadratic form of Codex's plumbed spin structure on `bNewLoop`

For a real positive parameter `τ = s` the new B-loop `bNewLoop` has two segments, the exterior
radial segment (chart `chartN`, velocity `v₀ < 0`) and the neck segment (velocity real `< 0`).
For the line cocycle `c = spinCocycle (tateFiberSpin τ)` the two gluing coefficients are

* at the junction `z = r/2` (`z₁ = r`): `c = √2` (`coeff_join`, from `tateP1Spin_Nref_e1`);
* at the seam `z₁ = s/r` (`z = 2/r`): `c = 2i / (√2 ρ)` with `ρ = neckSpinRoot τ`
  (`coeff_seam`, from `spinClutching_second` and `tateP1Spin_Nref_e2`).

A square-root lift `u` of the velocity is purely imaginary with constant sign on each segment, so
it is periodic iff `2i/(√2 ρ) > 0`, i.e. iff `ρ = neckRootRef τ = i·e^{log s/2}`:

* **`bNewLoop_spinLiftPeriodic_iff`**: `SpinLiftPeriodic … bNewLoop ↔ tateDelta τ = false`;
* **`bNewLoop_spinQuadratic`**: `q(bNewLoop) = if tateDelta τ then 0 else 1`.

`tateDelta τ` records which square root of `−τ` Codex's `neckSpinRoot τ` (pinned to
`−i·exp(Log τ/2)`, so `tateDelta τ = true`, `tateDelta_eq_true`) is. So the B-part of the characteristic identity of `I₀` for this loop is
exactly `tateDelta τ = true` (`bNewLoop_spinQuadratic_eq_zero_iff`).
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped ComplexOrder

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.Plumbing.TatePlumbing
open ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.ThetaBridge
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1

section Spin

variable (τ : Parameter) {s : ℝ} (hs : τ.value = s) (hs0 : 0 < s)
variable (r : ℝ) (hr : 1 / 4 < r) (hr1 : r < 1)

/-- The exterior point `z = w` (for `1/8 < |w| < 8`). -/
abbrev extPt (w : ℂ) : tateBase.exterior := (extP1.chart tateNref).symm w

theorem tateFiberSpin_atlas : tateFiberSpin τ = (tateFiberSpin τ : SpinAtlas (tFib τ)) := rfl

include hr hr1 in
/-- **The junction coefficient** `c(chartN → neck)` at `z = r/2` is `√2`. -/
theorem coeff_join :
    (spinCocycle (tateFiberSpin τ)).coeff (Sum.inl tateNref) (Sum.inr ()) ((r / 2 : ℝ) : ℂ) =
      (Real.sqrt 2 : ℂ) := by
  have hr0 : 0 < r := by linarith
  set w : ℂ := ((r / 2 : ℝ) : ℂ)
  have hwn : ‖w‖ = r / 2 := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r / 2)]
  have hext : 1 / 8 < ‖w‖ ∧ ‖w‖ < 8 := by rw [hwn]; constructor <;> linarith
  set x := extPt w with hxdef
  have hx : (x : ProjLine) = (w : ProjLine) := extP1_N_symm hext
  have hsrc : (x : ProjLine) ∈ tateBase.first.source := by
    change (x : ProjLine) ∈ (scaledChart chartN).source
    rw [hx, mem_scaledChart_source, chartN_coe, hwn]
    exact ⟨mem_chartN_source.mpr (OnePoint.coe_ne_infty w), by linarith⟩
  have hfs : x ∈ (firstBranch tateBase τ).source := by
    apply firstBranch_mem_source tateBase τ x hsrc
    rw [tateBase_first_apply, hx, chartN_coe, norm_mul, hwn]; norm_num; linarith
  have hov : x ∈ (overlap tateBase τ).source := by rw [overlap_source]; exact Or.inl hfs
  have htgt : w ∈ ((tFib τ).chart (Sum.inl tateNref)).target := extP1_N_target hext
  have hp : ((tFib τ).chart (Sum.inl tateNref)).symm w = exteriorInclusion tateBase τ x := rfl
  have hmem : w ∈ (transition (tFib τ).chart (Sum.inl tateNref) (Sum.inr ())).source := by
    refine ⟨htgt, ?_⟩
    change ((tFib τ).chart (Sum.inl tateNref)).symm w ∈ ((tFib τ).chart (Sum.inr ())).source
    rw [hp]
    exact (mem_tateD_inr_source τ).mpr ⟨firstBranch tateBase τ x, (glue_first tateBase τ x hfs).symm⟩
  change spinLineCoeff (tateFiberSpin τ) (Sum.inl tateNref) (Sum.inr ()) w = _
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp]
  have hpN : exteriorInclusion tateBase τ x ∈ ((tFib τ).chart (Sum.inl tateNref)).source :=
    exterior_mem_tateD_Nref τ x
  have hpn : exteriorInclusion tateBase τ x ∈ ((tFib τ).chart (Sum.inr ())).source :=
    (mem_tateD_inr_source τ).mpr ⟨firstBranch tateBase τ x, (glue_first tateBase τ x hfs).symm⟩
  have hcomp := (tateFiberSpin τ).comp (Sum.inr ()) (Sum.inl tateNref) (Sum.inr ())
    (exteriorInclusion tateBase τ x) ⟨⟨hpn, hpN⟩, hpn⟩
  rw [(tateFiberSpin τ).self _ _ hpn, tateFiberSpin_change_neck τ tateNref x hov,
    spinClutching_first tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateNref x hfs,
    tateP1Spin_Nref_e1] at hcomp
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_two_ne_zero_complex
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← sq, sqrt_two_sq_complex]
  field_simp at hcomp
  exact hcomp

include hs hs0 hr hr1 in
/-- **The seam coefficient** `c(neck → chartN)` at `z₁ = s/r` is `2i / (√2 ρ)`. -/
theorem coeff_seam :
    (spinCocycle (tateFiberSpin τ)).coeff (Sum.inr ()) (Sum.inl tateNref) ((s / r : ℝ) : ℂ) =
      2 * Complex.I / ((Real.sqrt 2 : ℂ) * neckSpinRoot τ) := by
  have hr0 : 0 < r := by linarith
  have hsl := s_lt_sixteenth τ hs
  set z : ℂ := ((s / r : ℝ) : ℂ)
  have hzn : ‖z‖ = s / r := by
    simp only [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < s / r)]
  have hneck : z ∈ τ.neck := by
    change ‖τ.value‖ < ‖z‖ ∧ ‖z‖ < 1
    rw [hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hzn]
    constructor
    · rw [lt_div_iff₀ hr0]; nlinarith
    · rw [div_lt_one hr0]; linarith
  have hw : ((2 / r : ℂ)) ≠ 0 := div_ne_zero two_ne_zero (by exact_mod_cast hr0.ne')
  have hwn : ‖(2 / r : ℂ)‖ = 2 / r := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; norm_num
  have hext : 1 / 8 < ‖(2 / r : ℂ)‖ ∧ ‖(2 / r : ℂ)‖ < 8 := by
    rw [hwn]
    constructor
    · rw [lt_div_iff₀ hr0]; linarith
    · rw [div_lt_iff₀ hr0]; linarith
  let x : tateBase.exterior := ⟨((2 / r : ℂ) : ProjLine), (coe_mem_tateExterior_iff _).mpr hext⟩
  have hS : chartS (x : ProjLine) = (r / 2 : ℂ) := by
    change chartS ((2 / r : ℂ) : ProjLine) = _
    rw [chartS_coe hw, inv_div]
  have hN : chartN (x : ProjLine) = (2 / r : ℂ) := chartN_coe _
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hsrc : (x : ProjLine) ∈ tateBase.second.source := by
    change (x : ProjLine) ∈ (scaledChart chartS).source
    rw [mem_scaledChart_source, hS]
    refine ⟨mem_chartS_source.mpr (fun h => hw (OnePoint.coe_injective h)), ?_⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; norm_num; linarith
  have hss : x ∈ (secondBranch tateBase τ).source := by
    apply secondBranch_mem_source tateBase τ x hsrc
    rw [tateBase_second_apply, hS, mul_div_cancel₀ _ (two_ne_zero), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  have hov : x ∈ (overlap tateBase τ).source := by rw [overlap_source]; exact Or.inr hss
  have hsb : secondBranch tateBase τ x = ⟨z, hneck⟩ := by
    apply Subtype.ext
    rw [secondBranch_apply _ _ _ hss, tateBase_second_apply, hS, hs]
    simp only [z]
    push_cast
    field_simp
  have hp : ((tFib τ).chart (Sum.inr ())).symm z = exteriorInclusion tateBase τ x := by
    rw [tFib_inr_symm τ hneck, ← hsb, ← glue_second tateBase τ x hss]
  have htgt : z ∈ ((tFib τ).chart (Sum.inr ())).target := by
    change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
    exact hneck
  have hmem : z ∈ (transition (tFib τ).chart (Sum.inr ()) (Sum.inl tateNref)).source := by
    refine ⟨htgt, ?_⟩
    change ((tFib τ).chart (Sum.inr ())).symm z ∈ ((tFib τ).chart (Sum.inl tateNref)).source
    rw [hp]
    exact exterior_mem_tateD_Nref τ x
  change spinLineCoeff (tateFiberSpin τ) (Sum.inr ()) (Sum.inl tateNref) z = _
  rw [spinLineCoeff_of_mem _ _ _ hmem, hp, tateFiberSpin_change_neck τ tateNref x hov,
    spinClutching_second tateBase τ tateP1Atlas tateP1Spin tateE1 tateE2 tateNref x hss,
    tateP1Spin_Nref_e2, tateBase_second_apply, hS, hN]
  have hρ := neckSpinRoot_ne_zero τ
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_two_ne_zero_complex
  field_simp

/-! ### The square-root lift along `bNewLoop` -/

variable (hb : b0 s r + b1 s r ≤ 3)

include hs in
theorem nkCurve_one_real (hr0 : 0 < r) : nkCurve τ r s 1 = ((s / r : ℝ) : ℂ) := by
  rw [nkCurve_one, neckCrossing_one τ r hr0, hs]; push_cast; rfl

/-- Both velocities are real and negative. -/
theorem bNew_deriv_neg (k : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ d : ℝ, d < 0 ∧ deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve k) t = (d : ℂ) := by
  refine Fin.cases ?_ (fun j => ?_) k
  · exact ⟨v0 r, v0_neg hr hr1, by rw [bNewChain_curve0, (radialSeg_hasDerivAt r t).deriv]⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    have hr0 : 0 < r := by linarith
    refine ⟨herm' (b0 s r) (b1 s r) t *
      (r * Real.exp (nL s r * herm (b0 s r) (b1 s r) t)) * nL s r, ?_, ?_⟩
    · have h1 := herm'_pos (b0_pos' τ hs hs0 r hr hr1) (b1_pos' τ hs hs0 r hr hr1) hb ht
      have h2 : 0 < r * Real.exp (nL s r * herm (b0 s r) (b1 s r) t) :=
        mul_pos hr0 (Real.exp_pos _)
      exact mul_neg_of_pos_of_neg (mul_pos h1 h2) (nL_neg hs0 (s_lt_r_sq τ hs r hr))
    · rw [Fin.succ_zero_eq_one, bNewChain_curve1, (nkCurve_hasDerivAt τ r t).deriv,
        neckCrossing_real τ hs hs0 r hr, crossingLog_real τ hs hs0 r hr]
      push_cast
      ring

theorem re_im_of_pos {u : ℂ} {d : ℝ} (hd : d < 0) (h : 0 < 1 * u ^ 2 * (d : ℂ)) :
    u.re = 0 ∧ u.im ≠ 0 := by
  have hre : (1 * u ^ 2 * (d : ℂ)).re = (u.re ^ 2 - u.im ^ 2) * d := by
    simp only [one_mul, sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him' : (1 * u ^ 2 * (d : ℂ)).im = 2 * u.re * u.im * d := by
    simp only [one_mul, sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [Complex.lt_def, hre, him', Complex.zero_re, Complex.zero_im] at h
  obtain ⟨h1, h2⟩ := h
  have hd' : d ≠ 0 := hd.ne
  have him : u.im ≠ 0 := by
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg u.re]
  refine ⟨?_, him⟩
  have : u.re * (2 * u.im * d) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exfalso
    rcases mul_eq_zero.mp h with h' | h'
    · exact him (by linarith)
    · exact hd' h'

theorem pos_mul_of_ne_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) : 0 < g 0 * g 1 := by
  by_contra hcon
  push_neg at hcon
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rcases le_total (g 0) 0 with ha | ha
  · rcases le_total (g 1) 0 with hb | hb
    · have : 0 ≤ g 0 * g 1 := mul_nonneg_of_nonpos_of_nonpos ha hb
      have : g 0 * g 1 = 0 := le_antisymm hcon this
      rcases mul_eq_zero.mp this with h | h
      · exact hne 0 h0 h
      · exact hne 1 h1 h
    · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one hg ⟨ha, hb⟩
      exact hne t ht htz
  · rcases le_total (g 1) 0 with hb | hb
    · obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' zero_le_one hg ⟨hb, ha⟩
      exact hne t ht htz
    · have : 0 ≤ g 0 * g 1 := mul_nonneg ha hb
      have : g 0 * g 1 = 0 := le_antisymm hcon this
      rcases mul_eq_zero.mp this with h | h
      · exact hne 0 h0 h
      · exact hne 1 h1 h

/-- `SpinLiftPeriodic` for `bNewLoop`, unfolded on its two segments. -/
theorem bNew_spinLift_iff :
    ArithCoh.Theta.SpinLiftPeriodic (tFib τ) (spinCocycle (tateFiberSpin τ)) (fun _ _ => 1)
        (bNewLoop τ hs hs0 r hr hr1 hb).toImmersedLoop ↔
      ∃ u : Fin 2 → ℝ → ℂ, (∀ k, ContinuousOn (u k) (Icc 0 1)) ∧
        (∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
          0 < 1 * u k t ^ 2 * deriv ((bNewChain τ hs hs0 r hr hr1 hb).curve k) t) ∧
        u 0 1 = (spinCocycle (tateFiberSpin τ)).coeff (Sum.inl tateNref) (Sum.inr ())
          ((r / 2 : ℝ) : ℂ) * u 1 0 ∧
        u 1 1 = (spinCocycle (tateFiberSpin τ)).coeff (Sum.inr ()) (Sum.inl tateNref)
          ((s / r : ℝ) : ℂ) * u 0 0 := by
  have hr0 : 0 < r := by linarith
  constructor
  · rintro ⟨u, h1, h2, h3, h4⟩
    refine ⟨u, h1, h2, ?_, ?_⟩
    · have h := h3 ⟨0, Nat.one_pos⟩
      change u 0 1 = (spinCocycle (tateFiberSpin τ)).coeff
        ((bNewChain τ hs hs0 r hr hr1 hb).index 0)
        ((bNewChain τ hs hs0 r hr hr1 hb).index 1)
        ((bNewChain τ hs hs0 r hr hr1 hb).curve 0 1) * u 1 0 at h
      rw [bNewChain_index0, bNewChain_index1, bNewChain_curve0, radialSeg_one] at h
      exact h
    · change u (Fin.last 1) 1 = (spinCocycle (tateFiberSpin τ)).coeff
        ((bNewChain τ hs hs0 r hr hr1 hb).index (Fin.last 1))
        ((bNewChain τ hs hs0 r hr hr1 hb).index 0)
        ((bNewChain τ hs hs0 r hr hr1 hb).curve (Fin.last 1) 1) * u 0 0 at h4
      rw [show (Fin.last 1 : Fin 2) = 1 from rfl, bNewChain_index1, bNewChain_index0,
        bNewChain_curve1, nkCurve_one_real τ hs r hr0] at h4
      exact h4
  · rintro ⟨u, h1, h2, h3, h4⟩
    refine ⟨u, h1, h2, fun k => ?_, ?_⟩
    · obtain ⟨kv, hk⟩ := k
      have hk0 : kv = 0 := by change kv < 1 at hk; omega
      subst hk0
      change u 0 1 = (spinCocycle (tateFiberSpin τ)).coeff
        ((bNewChain τ hs hs0 r hr hr1 hb).index 0)
        ((bNewChain τ hs hs0 r hr hr1 hb).index 1)
        ((bNewChain τ hs hs0 r hr hr1 hb).curve 0 1) * u 1 0
      rw [bNewChain_index0, bNewChain_index1, bNewChain_curve0, radialSeg_one]
      exact h3
    · change u (Fin.last 1) 1 = (spinCocycle (tateFiberSpin τ)).coeff
        ((bNewChain τ hs hs0 r hr hr1 hb).index (Fin.last 1))
        ((bNewChain τ hs hs0 r hr hr1 hb).index 0)
        ((bNewChain τ hs hs0 r hr hr1 hb).curve (Fin.last 1) 1) * u 0 0
      rw [show (Fin.last 1 : Fin 2) = 1 from rfl, bNewChain_index1, bNewChain_index0,
        bNewChain_curve1, nkCurve_one_real τ hs r hr0]
      exact h4

include hs hs0 in
theorem neckRootRef_real :
    neckRootRef τ = Complex.I * ((Real.exp (Real.log s / 2) : ℝ) : ℂ) := by
  rw [neckRootRef_eq, hs, ← Complex.ofReal_log hs0.le, Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **The square-root lift along `bNewLoop` is periodic iff Codex's neck root is the
reference root `i·e^{log s/2}`.** -/
theorem bNewLoop_spinLiftPeriodic_iff' :
    ArithCoh.Theta.SpinLiftPeriodic (tFib τ) (spinCocycle (tateFiberSpin τ)) (fun _ _ => 1)
        (bNewLoop τ hs hs0 r hr hr1 hb).toImmersedLoop ↔ neckSpinRoot τ = neckRootRef τ := by
  rw [bNew_spinLift_iff, coeff_join τ r hr hr1, coeff_seam τ hs hs0 r hr hr1]
  set σ := Real.exp (Real.log s / 2) with hσdef
  have hσ : 0 < σ := Real.exp_pos _
  have href := neckRootRef_real τ hs hs0
  rw [← hσdef] at href
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  set κ := 2 / (Real.sqrt 2 * σ) with hκdef
  have hκ : 0 < κ := by positivity
  have hσC : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  have hs2C : (Real.sqrt 2 : ℂ) ≠ 0 := sqrt_two_ne_zero_complex
  have hc_pos : 2 * Complex.I / ((Real.sqrt 2 : ℂ) * (Complex.I * (σ : ℂ))) = (κ : ℂ) := by
    rw [hκdef]
    push_cast
    field_simp
  have hc_neg : 2 * Complex.I / ((Real.sqrt 2 : ℂ) * -(Complex.I * (σ : ℂ))) = ((-κ : ℝ) : ℂ) := by
    rw [hκdef]
    push_cast
    field_simp
  constructor
  · rintro ⟨u, hcont, hpos, hj, hseam⟩
    by_contra hne
    have hρ := (neckSpinRoot_eq_or τ).resolve_left hne
    rw [hρ, href, hc_neg] at hseam
    have hri : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, (u k t).re = 0 ∧ (u k t).im ≠ 0 := by
      intro k t ht
      obtain ⟨d, hd, hdd⟩ := bNew_deriv_neg τ hs hs0 r hr hr1 hb k ht
      have h := hpos k t ht
      rw [hdd] at h
      exact re_im_of_pos hd h
    have hg : ∀ k, 0 < (u k 0).im * (u k 1).im := fun k =>
      pos_mul_of_ne_zero (g := fun t => (u k t).im)
        (Complex.continuous_im.comp_continuousOn (hcont k)) (fun t ht => (hri k t ht).2)
    have hj' : (u 0 1).im = Real.sqrt 2 * (u 1 0).im := by
      rw [hj]; simp [Complex.mul_im]
    have hs' : (u 1 1).im = -κ * (u 0 0).im := by
      rw [hseam]; simp [Complex.mul_im]
    have h0 := hg 0
    have h1 := hg 1
    rw [hj'] at h0
    rw [hs'] at h1
    have hP : 0 < (u 0 0).im * (u 1 0).im := by
      have : 0 < Real.sqrt 2 * ((u 0 0).im * (u 1 0).im) := by linarith
      exact pos_of_mul_pos_right this hs2.le
    have hN : (u 1 0).im * (-κ * (u 0 0).im) = -κ * ((u 0 0).im * (u 1 0).im) := by ring
    rw [hN] at h1
    nlinarith
  · intro hρ
    rw [hρ, href, hc_pos]
    let g : ℝ → ℝ := fun t => (1 - t) / Real.sqrt 2 + t * κ
    have hgpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with h | h
      · simp only [g, h, sub_self, zero_div, one_mul, zero_add]; exact hκ
      · have : 0 < (1 - t) / Real.sqrt 2 := div_pos (by linarith) hs2
        have : 0 ≤ t * κ := mul_nonneg ht.1 hκ.le
        simp only [g]; linarith
    refine ⟨fun k t => if (k : ℕ) = 0 then Complex.I else Complex.I * ((g t : ℝ) : ℂ),
      ?_, ?_, ?_, ?_⟩
    · intro k
      beta_reduce
      split_ifs
      · exact continuousOn_const
      · apply Continuous.continuousOn
        simp only [g]
        fun_prop
    · intro k t ht
      obtain ⟨d, hd, hdd⟩ := bNew_deriv_neg τ hs hs0 r hr hr1 hb k ht
      rw [hdd]
      beta_reduce
      split_ifs
      · rw [show (1 : ℂ) * Complex.I ^ 2 * (d : ℂ) = ((-d : ℝ) : ℂ) by
          push_cast; rw [Complex.I_sq]; ring]
        exact_mod_cast neg_pos.mpr hd
      · rw [show (1 : ℂ) * (Complex.I * ((g t : ℝ) : ℂ)) ^ 2 * (d : ℂ) =
            ((-(g t ^ 2 * d) : ℝ) : ℂ) by
          push_cast; rw [mul_pow, Complex.I_sq]; ring]
        have := hgpos t ht
        have h2 := mul_pos (pow_pos this 2) (neg_pos.mpr hd)
        exact_mod_cast (by linarith [h2, show g t ^ 2 * -d = -(g t ^ 2 * d) by ring] :
          0 < -(g t ^ 2 * d))
    · simp only [Fin.val_zero, if_true, Fin.val_one, one_ne_zero, if_false, g]
      push_cast
      field_simp
      ring
    · simp only [Fin.val_zero, if_true, Fin.val_one, one_ne_zero, if_false, g]
      push_cast
      ring

/-- **`SpinLiftPeriodic` along `bNewLoop` iff `tateDelta τ = false`.** -/
theorem bNewLoop_spinLiftPeriodic_iff :
    ArithCoh.Theta.SpinLiftPeriodic (tFib τ) (spinCocycle (tateFiberSpin τ)) (fun _ _ => 1)
        (bNewLoop τ hs hs0 r hr hr1 hb).toImmersedLoop ↔ tateDelta τ = false := by
  rw [bNewLoop_spinLiftPeriodic_iff', tateDelta_false_iff]

/-- **The spin quadratic form of Codex's spin structure on the new B-loop**:
`q(bNewLoop) = if tateDelta τ then 0 else 1`. -/
theorem bNewLoop_spinQuadratic :
    ArithCoh.Theta.spinQuadratic (tFib τ) (spinCocycle (tateFiberSpin τ))
        (spinData_spinCocycle (tateFiberSpin τ)) (bNewLoop τ hs hs0 r hr hr1 hb).toImmersedLoop =
      if tateDelta τ then 0 else 1 := by
  classical
  rw [spinQuadratic_spinCocycle_eq_one]
  unfold ArithCoh.Theta.spinQuadraticOf
  by_cases hδ : tateDelta τ = true
  · rw [if_neg, if_pos hδ]
    rw [bNewLoop_spinLiftPeriodic_iff]
    simp [hδ]
  · rw [if_pos, if_neg hδ]
    rw [bNewLoop_spinLiftPeriodic_iff]
    simpa using hδ

/-- **The B-part of the characteristic identity for `bNewLoop` is `tateDelta τ = true`.** -/
theorem bNewLoop_spinQuadratic_eq_zero_iff :
    ArithCoh.Theta.spinQuadratic (tFib τ) (spinCocycle (tateFiberSpin τ))
        (spinData_spinCocycle (tateFiberSpin τ)) (bNewLoop τ hs hs0 r hr hr1 hb).toImmersedLoop =
      0 ↔ tateDelta τ = true := by
  rw [bNewLoop_spinQuadratic]
  cases tateDelta τ <;> simp

end Spin

end ArithCoh.Jorgenson.Degeneration.PairZero
