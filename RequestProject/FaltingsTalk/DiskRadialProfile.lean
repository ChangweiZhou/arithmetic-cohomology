import Mathlib
import RequestProject.Analysis.LaplacianHolomorphicComp
import RequestProject.Archimedean.ChartWirtingerLaplacian

/-! # Faltings talk §3, M4b: a subharmonic radial test profile on the disk

`rotRamp y = ∫₀^y H` (`H` the smooth transition) is a smooth convex ramp: `0` for `y ≤ 0`, and
`y − C` for `y ≥ 1` (`0 ≤ C ≤ 1`). With `Φ_λ(y) = λ rotRamp(y/λ)`, the radial profile
  `τ(u) = Φ_λ(log r − log |u|)`
vanishes for `|u| ≥ r`, equals `log r − λC − log|u|` for `0 < |u| ≤ r e^{−λ}`, satisfies
`0 ≤ τ ≤ log(r/|u|)`, and is locally `Φ_λ ∘ Re ∘ G` with `G` holomorphic. Its Hessian trace is
`|G'|² Φ_λ''(Re G) ≥ 0` (`rotPhiC_laplacian`), i.e. `τ` is subharmonic off `0`.
-/

noncomputable section
set_option autoImplicit false
open Set Real
open scoped ContDiff Topology

namespace ArithCoh.FaltingsTalk

/-- The smooth convex ramp. -/
def rotRamp (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.smoothTransition t

theorem rotRamp_hasDerivAt (y : ℝ) : HasDerivAt rotRamp (Real.smoothTransition y) y :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt

theorem rotRamp_contDiff : ContDiff ℝ ∞ rotRamp := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun y => (rotRamp_hasDerivAt y).differentiableAt, ?_⟩
  rw [show deriv rotRamp = Real.smoothTransition from funext fun y => (rotRamp_hasDerivAt y).deriv]
  exact Real.smoothTransition.contDiff

theorem rotRamp_of_nonpos {y : ℝ} (hy : y ≤ 0) : rotRamp y = 0 := by
  unfold rotRamp
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => by
    rw [uIcc_of_ge hy] at ht
    exact Real.smoothTransition.zero_of_nonpos ht.2)]
  simp

theorem rotRamp_nonneg (y : ℝ) : 0 ≤ rotRamp y := by
  rcases le_total y 0 with hy | hy
  · rw [rotRamp_of_nonpos hy]
  · exact intervalIntegral.integral_nonneg hy fun t _ => Real.smoothTransition.nonneg t

theorem rotRamp_le {y : ℝ} (hy : 0 ≤ y) : rotRamp y ≤ y := by
  have h := intervalIntegral.integral_mono_on hy
    (Real.smoothTransition.continuous.intervalIntegrable 0 y)
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 y)
    (fun t _ => Real.smoothTransition.le_one t)
  simpa [rotRamp] using h

/-- The constant of the affine part. -/
def rotRampC : ℝ := 1 - rotRamp 1

theorem rotRampC_mem : 0 ≤ rotRampC ∧ rotRampC ≤ 1 := by
  unfold rotRampC
  constructor
  · linarith [rotRamp_le zero_le_one]
  · linarith [rotRamp_nonneg 1]

theorem rotRamp_of_one_le {y : ℝ} (hy : 1 ≤ y) : rotRamp y = y - rotRampC := by
  have hc := Real.smoothTransition.continuous
  unfold rotRamp rotRampC rotRamp
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hc.intervalIntegrable 0 1)
    (hc.intervalIntegrable 1 y),
    intervalIntegral.integral_congr (a := 1) (b := y) (g := fun _ => (1 : ℝ)) (fun t ht => by
      rw [uIcc_of_le hy] at ht
      exact Real.smoothTransition.one_of_one_le ht.1)]
  simp
  ring

/-- The scaled ramp `Φ_λ(y) = λ rotRamp(y/λ)`. -/
def rotPhi (lam y : ℝ) : ℝ := lam * rotRamp (y / lam)

theorem rotPhi_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    HasDerivAt (rotPhi lam) (Real.smoothTransition (y / lam)) y := by
  have h := ((rotRamp_hasDerivAt (y / lam)).comp y ((hasDerivAt_id y).div_const lam)).const_mul lam
  convert h using 1
  field_simp

theorem rotPhi_contDiff (lam : ℝ) : ContDiff ℝ ∞ (rotPhi lam) :=
  contDiff_const.mul (rotRamp_contDiff.comp (contDiff_id.div_const lam))

theorem rotPhi_of_nonpos {lam y : ℝ} (hlam : 0 < lam) (hy : y ≤ 0) : rotPhi lam y = 0 := by
  rw [rotPhi, rotRamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy hlam.le), mul_zero]

theorem rotPhi_nonneg {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : 0 ≤ rotPhi lam y :=
  mul_nonneg hlam.le (rotRamp_nonneg _)

theorem rotPhi_le {lam y : ℝ} (hlam : 0 < lam) (hy : 0 ≤ y) : rotPhi lam y ≤ y := by
  have := rotRamp_le (div_nonneg hy hlam.le)
  unfold rotPhi
  calc lam * rotRamp (y / lam) ≤ lam * (y / lam) := by gcongr
    _ = y := by field_simp

theorem rotPhi_of_le {lam y : ℝ} (hlam : 0 < lam) (hy : lam ≤ y) :
    rotPhi lam y = y - lam * rotRampC := by
  rw [rotPhi, rotRamp_of_one_le ((one_le_div hlam).mpr hy)]
  field_simp

/-- The complex-valued `w ↦ Φ_λ(Re w)`. -/
def rotPhiC (lam : ℝ) (w : ℂ) : ℂ := (rotPhi lam w.re : ℂ)

theorem hasFDerivAt_ofReal_comp_re {g : ℝ → ℝ} {g' : ℝ} {w : ℂ} (hg : HasDerivAt g g' w.re) :
    HasFDerivAt (fun v : ℂ => (g v.re : ℂ)) (g' • (Complex.ofRealCLM.comp Complex.reCLM)) w := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp w (hg.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt)
  convert h using 1
  ext v
  simp [mul_comm]

theorem fderiv_ofReal_comp_re {g g' : ℝ → ℝ} (hg : ∀ y, HasDerivAt g (g' y) y) (u v : ℂ) :
    fderiv ℝ (fun v : ℂ => (g v.re : ℂ)) u v = (g' u.re : ℂ) * (v.re : ℂ) := by
  rw [(hasFDerivAt_ofReal_comp_re (hg u.re)).fderiv]
  simp

/-- **Hessian trace of `Φ_λ ∘ Re`**: it is the real number `Φ_λ''(Re z) ≥ 0`. -/
theorem rotPhiC_laplacian {lam : ℝ} (hlam : 0 < lam) (z : ℂ) :
    ArithCoh.Archimedean.localEuclideanLaplacian (rotPhiC lam) z =
      ((deriv (fun y => Real.smoothTransition (y / lam)) z.re : ℝ) : ℂ) ∧
      0 ≤ deriv (fun y => Real.smoothTransition (y / lam)) z.re := by
  have hc : ContDiffAt ℝ 2 (rotPhiC lam) z :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_infty.mp (rotPhi_contDiff lam) 2).comp
      Complex.reCLM.contDiff)).contDiffAt
  have hd : ∀ y, HasDerivAt (fun y => Real.smoothTransition (y / lam))
      (deriv (fun y => Real.smoothTransition (y / lam)) y) y := fun y =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero |>.comp
      (differentiable_id.div_const lam) y).hasDerivAt
  refine ⟨?_, Monotone.deriv_nonneg fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right hab hlam.le)⟩
  rw [ArithCoh.Archimedean.localEuclideanLaplacian_eq_directional hc]
  have h1 : (fun u => fderiv ℝ (rotPhiC lam) u 1) =
      fun u => ((Real.smoothTransition (u.re / lam) : ℝ) : ℂ) := by
    funext u
    rw [show rotPhiC lam = fun v : ℂ => (rotPhi lam v.re : ℂ) from rfl,
      fderiv_ofReal_comp_re (rotPhi_hasDerivAt hlam) u 1]
    simp
  have h2 : (fun u => fderiv ℝ (rotPhiC lam) u Complex.I) = fun _ => 0 := by
    funext u
    rw [show rotPhiC lam = fun v : ℂ => (rotPhi lam v.re : ℂ) from rfl,
      fderiv_ofReal_comp_re (rotPhi_hasDerivAt hlam) u Complex.I]
    simp
  rw [h1, h2, fderiv_const_apply, ContinuousLinearMap.zero_apply, add_zero,
    fderiv_ofReal_comp_re (g := fun y => Real.smoothTransition (y / lam)) hd z 1]
  simp

/-! ### The radial profile -/

/-- `τ(u) = Φ_λ(log r − log |u|)`. -/
def rotProfile (r lam : ℝ) (u : ℂ) : ℝ := rotPhi lam (Real.log r - Real.log ‖u‖)

theorem rotProfile_nonneg {r lam : ℝ} (hlam : 0 < lam) (u : ℂ) : 0 ≤ rotProfile r lam u :=
  rotPhi_nonneg hlam _

theorem rotProfile_eq_zero {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) {u : ℂ} (hu : r ≤ ‖u‖) :
    rotProfile r lam u = 0 :=
  rotPhi_of_nonpos hlam (by linarith [Real.log_le_log hr hu])

theorem rotProfile_le {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ‖u‖ < r) : rotProfile r lam u ≤ Real.log (r / ‖u‖) := by
  have hn := norm_pos_iff.mpr hu0
  rw [Real.log_div hr.ne' hn.ne']
  exact rotPhi_le hlam (by linarith [Real.log_le_log hn hu.le])

theorem rotProfile_near_zero {r lam : ℝ} (hr : 0 < r) (hlam : 0 < lam) {u : ℂ} (hu0 : u ≠ 0)
    (hu : ‖u‖ ≤ r * Real.exp (-lam)) :
    rotProfile r lam u = Real.log r - lam * rotRampC - Real.log ‖u‖ := by
  have hn := norm_pos_iff.mpr hu0
  have h := Real.log_le_log hn hu
  rw [Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  rw [rotProfile, rotPhi_of_le hlam (by linarith)]
  ring

/-- Locally, `τ = Φ_λ ∘ Re ∘ G` with `G` holomorphic (a branch of `log r − log u`). -/
theorem rotProfile_eq_comp {r lam : ℝ} {u : ℂ} (hu : u ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G u ∧
      (fun v => (rotProfile r lam v : ℂ)) = rotPhiC lam ∘ G := by
  by_cases hs : u ∈ Complex.slitPlane
  · refine ⟨fun v => (Real.log r : ℂ) - Complex.log v,
      analyticAt_const.sub (analyticAt_clog hs), ?_⟩
    funext v
    simp [rotPhiC, rotProfile, Complex.log_re]
  · have hs' : -u ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff] at hs ⊢
      push_neg at hs
      left
      have : u.re ≠ 0 := fun h0 => hu (Complex.ext h0 hs.2)
      simp only [Complex.neg_re]
      exact neg_pos.mpr (lt_of_le_of_ne hs.1 this)
    refine ⟨fun v => (Real.log r : ℂ) - Complex.log (-v),
      analyticAt_const.sub ((analyticAt_clog hs').comp (analyticAt_id.neg)), ?_⟩
    funext v
    simp [rotPhiC, rotProfile, Complex.log_re]

end ArithCoh.FaltingsTalk
