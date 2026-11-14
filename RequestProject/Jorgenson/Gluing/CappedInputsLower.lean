module

public import RequestProject.Jorgenson.Gluing.CappedInputsCyl

/-!
# Capped inputs, part 4: the lower bound of the cap-pair DtN identification (T6)

* `capDiskOp₂ C₁ C₂` (`= capDiskOp C₁ C₂` for equal cut radii, `capDiskOp₂_eq`): the mode-block
  operator `(2π) • diag(capDiskEntry C₁.cutDtN, capDiskEntry C₂.cutDtN)` for cap mode solutions
  with possibly different cuts `S₁`, `S₂`; bounded entries (`abs_capDiskEntry_le`) and the
  quadratic form `hasSum_inner_map_lpMul`, `inner_capDiskOp₂`;
* `mode_lower_tip`, `cm_lower`: the one-dimensional Dirichlet principle for one Fourier mode of
  a chart function, with a vanishing tip error;
* **`chart_lower`**: for a `C¹` chart function `g` and a cut `√2 δ < r`,
  `2π Σₙ capDiskEntry(cutDtN) n |γ_r(g)ₙ|² ≤ ∫_{|z|<r} (wq |∂̄g|² + μ wm |g|²)`;
* **`capPair_lower`**: the quadratic form of `capDiskOp₂` on the trace of a smooth pair is at most
  `q + μ m` of the cap-pair model.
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
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Convergence

/-! ### The cap-pair operator for two cuts -/

/-- **The DtN of the two cap disks** for cap mode solutions at cuts `S₁`, `S₂`. -/
def capDiskOp₂ {δ μ S₁ S₂ : ℝ} (C₁ : CapModeSolutions δ μ S₁) (C₂ : CapModeSolutions δ μ S₂) :
    TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  (2 * π) • modeBlockOp (diagBlock (capDiskEntry C₁.cutDtN) (capDiskEntry C₂.cutDtN))

theorem capDiskOp₂_eq {δ μ S : ℝ} (C₁ C₂ : CapModeSolutions δ μ S) :
    capDiskOp₂ C₁ C₂ = capDiskOp C₁ C₂ := rfl

/-- **The entries of the cap disk DtN are bounded.** -/
theorem abs_capDiskEntry_le {δ μ S : ℝ} (hδ : 0 < δ) (hμ : 0 < μ)
    (hS : Real.log (Real.sqrt 2 * δ) < S) (C : CapModeSolutions δ μ S) :
    ∃ K, ∀ n, |capDiskEntry C.cutDtN n| ≤ K := by
  set T := S - Real.log (Real.sqrt 2 * δ)
  have hT : 0 < T := by simp only [T]; linarith
  set q₀ := Real.exp (-2 * Real.sqrt (4 * μ) * T)
  have hs4 : 0 < Real.sqrt (4 * μ) := Real.sqrt_pos.2 (by linarith)
  have hq₀ : q₀ < 1 := by
    simp only [q₀]; rw [Real.exp_lt_one_iff]; nlinarith
  have hq₀0 : 0 < 1 - q₀ := by linarith
  refine ⟨1 / 4 * (2 * (1 + Real.sqrt (4 * μ)) / (1 - q₀) + 1), fun n => ?_⟩
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκs : Real.sqrt (4 * μ) ≤ κ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ν])
  have hκu : κ ≤ |ν| + Real.sqrt (4 * μ) := collarKappa_le_abs_add ν hμ.le
  have hb := C.robin_nonneg hδ hμ.le hS.le n
  have hβ : C.cutDtN n = capDtN κ T (C.robin n) := by
    rw [C.cutDtN_eq hδ hμ hS.le n]; rfl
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

/-- The quadratic form of a bounded diagonal multiplier. -/
theorem hasSum_inner_map_lpMul {d : ℤ → ℝ} {K : ℝ} (hd : ∀ n, |d n| ≤ K) (x : CircleTraceSpace) :
    HasSum (fun n => d n * ‖(Realify.down x : lp (fun _ : ℤ => ℂ) 2) n‖ ^ 2)
      ⟪Realify.map (lpMul d) x, x⟫_ℝ := by
  have h := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (lpMul d (Realify.down x))
    (Realify.down x))
  convert h using 1
  · funext n
    rw [lpMul_apply hd, RCLike.inner_apply]
    simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem inner_capDiskOp₂ {δ μ S₁ S₂ : ℝ} (C₁ : CapModeSolutions δ μ S₁)
    (C₂ : CapModeSolutions δ μ S₂) (φ : TwoCircleTraceSpace) :
    ⟪capDiskOp₂ C₁ C₂ φ, φ⟫_ℝ = 2 * π *
      (⟪Realify.map (lpMul (capDiskEntry C₁.cutDtN)) φ.fst, φ.fst⟫_ℝ +
        ⟪Realify.map (lpMul (capDiskEntry C₂.cutDtN)) φ.snd, φ.snd⟫_ℝ) := by
  rw [capDiskOp₂, ContinuousLinearMap.smul_apply, real_inner_smul_left, WithLp.prod_inner_apply]
  rw [← modeBlockOp_diag_fst, ← modeBlockOp_diag_snd]
  rfl

/-! ### The Fourier coefficient bound -/

theorem norm_fourierCoeffOn_le {k : ℝ → ℂ} {M : ℝ} (hM : ∀ θ ∈ Icc (-π) π, ‖k θ‖ ≤ M)
    (n : ℤ) : ‖fourierCoeffOn neg_pi_lt_pi k n‖ ≤ M := by
  have hpi := Real.pi_pos
  rw [fourierCoeffOn_eq, norm_smul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π)
    (f := fun θ => fchar n θ • k θ) (C := M) fun θ hθ => by
      rw [norm_smul, norm_fchar, one_mul]
      rw [uIoc_of_le neg_pi_lt_pi.le] at hθ
      exact hM θ (Ioc_subset_Icc_self hθ)
  rw [show |π - -π| = 2 * π by rw [abs_of_pos (by linarith)]; ring] at h
  rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (by linarith)), show π - -π = 2 * π by ring]
  calc 1 / (2 * π) * ‖∫ θ in -π..π, fchar n θ • k θ‖ ≤ 1 / (2 * π) * (M * (2 * π)) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by field_simp

/-! ### One mode -/

section Mode

variable {L μ r : ℝ}

theorem capTau_log_ge (hr : Real.sqrt 2 * capRadius L < r) :
    2 ≤ capTau (capRadius L) (Real.log r) := by
  rw [← capTau_log_sqrt_two_mul (capRadius_pos L)]
  exact capTau_mono (Real.log_le_log (sqrt_two_mul_capRadius_pos L) hr.le)

theorem log_sqrt_two_lt (hr : Real.sqrt 2 * capRadius L < r) :
    Real.log (Real.sqrt 2 * capRadius L) < Real.log r :=
  Real.log_lt_log (sqrt_two_mul_capRadius_pos L) hr

/-- **One real mode**: the Dirichlet principle against the decaying cap solution, with a tip
error `→ 0`. -/
theorem mode_lower_tip (hμ : 0 ≤ μ) (hr : Real.sqrt 2 * capRadius L < r) (n : ℤ)
    {f f' F : ℝ → ℝ} {M : ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : Continuous f')
    (hfF : ∀ s, f s = Real.exp (s / 2) * F s) (hF : ∀ s ≤ Real.log r, |F s| ≤ M) :
    ∃ err : ℝ → ℝ, Tendsto err atBot (𝓝 0) ∧ ∀ a ≤ Real.log r,
      1 / 4 * ((capModeSolutions (capRadius_pos L) hμ (Real.log r)).cutDtN n -
          ((n : ℝ) + 1 / 2)) * f (Real.log r) ^ 2 + err a ≤
        ∫ s in a..Real.log r, capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          f f' s := by
  set δ := capRadius L
  have hδ : 0 < δ := capRadius_pos L
  set S := Real.log r
  set C := capModeSolutions hδ hμ S
  set ν : ℝ := (n : ℝ) + 1 / 2
  set u := C.u n
  set u' := C.u' n
  set c := f S / u S
  have huS : u S ≠ 0 := C.hS n
  have hpS : capPhi δ S = 0 := capPhi_cyl hδ (capTau_log_ge hr)
  refine ⟨fun a => c ^ 2 * capModeBoundary ν (capPhi δ) u u' a -
      c / 2 * (modeW ν (capPhi δ) u u' a * f a), ?_, fun a ha => ?_⟩
  · have h1 := (capModeSolutions_boundary_tendsto hδ hμ S n).const_mul (c ^ 2)
    have hFev : ∀ᶠ s in atBot, |F s| ≤ M := by
      filter_upwards [eventually_le_atBot S] with s hs using hF s hs
    have h2 := (modeW_mul_tendsto hδ hμ n hFev).const_mul (c / 2)
    have h := h1.sub h2
    simp only [mul_zero, sub_zero] at h
    refine h.congr fun a => ?_
    rw [hfF a]
    rfl
  · have h := mode_lower (c := c) hμ ha (fun s _ => capPhi_hasDerivAt hδ s)
      (fun s hs => C.hu n s hs.2) (fun s hs => C.hu' n s hs.2) (fun s _ => hf s)
      hf'.continuousOn
    have hfS : f S - c * u S = 0 := by simp only [c]; field_simp; simp
    have hBa := capModeBoundary_eq_modeW ν (capPhi δ) u u' a
    have hBS : c ^ 2 * capModeBoundary ν (capPhi δ) u u' S =
        1 / 4 * (C.cutDtN n - ν) * f S ^ 2 := by
      rw [capModeBoundary, hpS, neg_zero, Real.exp_zero]
      simp only [c, CapModeSolutions.cutDtN, u, u']
      have hu0 : C.u n S ≠ 0 := C.hS n
      field_simp
    rw [hfS] at h
    have key : c ^ 2 * (capModeBoundary ν (capPhi δ) u u' S -
          capModeBoundary ν (capPhi δ) u u' a) +
        2 * c * (1 / 4 * modeW ν (capPhi δ) u u' S * 0 -
          1 / 4 * modeW ν (capPhi δ) u u' a * (f a - c * u a)) =
        1 / 4 * (C.cutDtN n - ν) * f S ^ 2 +
          (c ^ 2 * capModeBoundary ν (capPhi δ) u u' a -
            c / 2 * (modeW ν (capPhi δ) u u' a * f a)) := by
      rw [← hBS, hBa]; ring
    rw [key] at h
    exact h

/-- The mode `G = e^{s/2} cm` and its derivative. -/
theorem hasDerivAt_cmG {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (n : ℤ) (s : ℝ) :
    HasDerivAt (fun s => (Real.exp (s / 2) : ℂ) * cm g n s)
      ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)) s := by
  have he : HasDerivAt (fun s : ℝ => (Real.exp (s / 2) : ℂ))
      ((Real.exp (s / 2) * (1 / 2) : ℝ) : ℂ) s :=
    (((hasDerivAt_id s).div_const 2).exp.congr_deriv (by simp)).ofReal_comp
  have h := he.mul (hasDerivAt_cm hg n s)
  convert h using 1
  push_cast; ring

theorem hasDerivAt_re_comp {G G' : ℝ → ℂ} {s : ℝ} (h : HasDerivAt G (G' s) s) :
    HasDerivAt (fun s => (G s).re) (G' s).re s := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h
  simpa using this

theorem hasDerivAt_im_comp {G G' : ℝ → ℂ} {s : ℝ} (h : HasDerivAt G (G' s) s) :
    HasDerivAt (fun s => (G s).im) (G' s).im s := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h
  simpa using this

theorem cylDens_eq_re_im (L μ : ℝ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    cylDens L μ g n s =
      capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).re)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).re) s +
        capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).im)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).im) s := by
  rw [cylDens_eq]
  simp only [capModeEnergyDensity, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- **One complex mode** of a chart function. -/
theorem cm_lower (hμ : 0 ≤ μ) (hr : Real.sqrt 2 * capRadius L < r) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (n : ℤ) :
    ∃ err : ℝ → ℝ, Tendsto err atBot (𝓝 0) ∧ ∀ a ≤ Real.log r,
      1 / 4 * ((capModeSolutions (capRadius_pos L) hμ (Real.log r)).cutDtN n -
          ((n : ℝ) + 1 / 2)) * ‖(Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)‖ ^ 2 +
          err a ≤ ∫ s in a..Real.log r, cylDens L μ g n s := by
  have hr0 : 0 < r := (sqrt_two_mul_capRadius_pos L).trans hr
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hcm : ∀ s ≤ Real.log r, ‖cm g n s‖ ≤ M := by
    intro s hs
    refine norm_fourierCoeffOn_le (fun θ _ => hM _ ?_) n
    rw [mem_closedBall, dist_zero_right, norm_cyl, ← Real.exp_log hr0]
    exact Real.exp_le_exp.mpr hs
  have hG := hasDerivAt_cmG hg n
  have hG'c : Continuous fun s => (Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s) :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
      ((continuous_cmD hg n).add (continuous_const.mul (continuous_cm hg n)))
  obtain ⟨e₁, he₁, h₁⟩ := mode_lower_tip (L := L) hμ hr n (F := fun s => (cm g n s).re) (M := M)
    (fun s => hasDerivAt_re_comp (hG s)) (Complex.continuous_re.comp hG'c)
    (fun s => Complex.re_ofReal_mul _ _)
    (fun s hs => (Complex.abs_re_le_norm _).trans (hcm s hs))
  obtain ⟨e₂, he₂, h₂⟩ := mode_lower_tip (L := L) hμ hr n (F := fun s => (cm g n s).im) (M := M)
    (fun s => hasDerivAt_im_comp (hG s)) (Complex.continuous_im.comp hG'c)
    (fun s => Complex.im_ofReal_mul _ _)
    (fun s hs => (Complex.abs_im_le_norm _).trans (hcm s hs))
  refine ⟨fun a => e₁ a + e₂ a, by simpa using he₁.add he₂, fun a ha => ?_⟩
  have i₁ := h₁ a ha
  have i₂ := h₂ a ha
  have hcG : Continuous fun s => (Real.exp (s / 2) : ℂ) * cm g n s :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_id.div_const 2))).mul
      (continuous_cm hg n)
  have hφ := capPhi_continuous (capRadius_pos L)
  have ci : ∀ (f f' : ℝ → ℝ), Continuous f → Continuous f' →
      IntervalIntegrable (capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L)) f f')
        volume a (Real.log r) := fun f f' hf hf' =>
    (continuousOn_capModeEnergyDensity hφ.continuousOn hf.continuousOn
      hf'.continuousOn).intervalIntegrable_of_Icc ha
  have hsum : ∫ s in a..Real.log r, cylDens L μ g n s =
      (∫ s in a..Real.log r, capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).re)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).re) s) +
        ∫ s in a..Real.log r, capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).im)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).im) s := by
    rw [← intervalIntegral.integral_add
      (f := capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).re)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).re))
      (g := capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi (capRadius L))
          (fun s => ((Real.exp (s / 2) : ℂ) * cm g n s).im)
          (fun s => ((Real.exp (s / 2) : ℂ) * (cmD g n s + 1 / 2 * cm g n s)).im))
      (ci _ _ (Complex.continuous_re.comp hcG)
      (Complex.continuous_re.comp hG'c)) (ci _ _ (Complex.continuous_im.comp hcG)
      (Complex.continuous_im.comp hG'c))]
    exact intervalIntegral.integral_congr fun s _ => cylDens_eq_re_im L μ g n s
  rw [hsum]
  have hn : ‖(Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)‖ ^ 2 =
      ((Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)).re ^ 2 +
        ((Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hn]
  linarith

end Mode

/-! ### One chart -/

section Chart

variable {L μ r : ℝ}

theorem capDiskDens_nonneg (hμ : 0 ≤ μ) (g : ℂ → ℂ) (z : ℂ) : 0 ≤ capDiskDens L μ g z := by
  unfold capDiskDens
  have := matchedWq_nonneg L z
  have := matchedWm_nonneg L z
  positivity

theorem continuous_capDiskDens {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (capDiskDens L μ g) := by
  have hd : Continuous (localDbar g) :=
    dbarCoefficient.continuous.comp (hg.continuous_fderiv one_ne_zero)
  unfold capDiskDens
  exact ((continuous_matchedWq L).mul (hd.norm.pow 2)).add
    (continuous_const.mul ((continuous_matchedWm L).mul (hg.continuous.norm.pow 2)))

/-- **The finite mode sums are bounded by the disk energy.** -/
theorem chart_lower_finset (hμ : 0 ≤ μ) (hr : Real.sqrt 2 * capRadius L < r) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) (F : Finset ℤ) :
    ∑ n ∈ F, 1 / 4 * ((capModeSolutions (capRadius_pos L) hμ (Real.log r)).cutDtN n -
        ((n : ℝ) + 1 / 2)) * ‖(Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)‖ ^ 2 ≤
      (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
  have hr0 : 0 < r := (sqrt_two_mul_capRadius_pos L).trans hr
  set S := Real.log r
  choose err herr hle using fun n => cm_lower (L := L) hμ hr hg n
  set A : ℤ → ℝ := fun n => 1 / 4 * ((capModeSolutions (capRadius_pos L) hμ S).cutDtN n -
    ((n : ℝ) + 1 / 2)) * ‖(Real.exp (S / 2) : ℂ) * cm g n S‖ ^ 2
  have hΦ := continuous_capDiskDens (L := L) (μ := μ) hg
  have hJ0 : ∀ s, 0 ≤ cylJ (capDiskDens L μ g) s := fun s =>
    intervalIntegral.integral_nonneg neg_pi_lt_pi.le fun θ _ =>
      mul_nonneg (by positivity) (capDiskDens_nonneg hμ g _)
  have hbound : ∀ a ≤ S, ∑ n ∈ F, (A n + err n a) ≤
      (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
    intro a ha
    have hci : ∀ n, IntervalIntegrable (cylDens L μ g n) volume a S := fun n =>
      (continuous_cylDens hg L μ n).intervalIntegrable _ _
    calc ∑ n ∈ F, (A n + err n a) ≤ ∑ n ∈ F, ∫ s in a..S, cylDens L μ g n s :=
          Finset.sum_le_sum fun n _ => hle n a ha
      _ = ∫ s in a..S, ∑ n ∈ F, cylDens L μ g n s :=
          (intervalIntegral.integral_finset_sum fun n _ => hci n).symm
      _ ≤ ∫ s in a..S, (2 * π)⁻¹ * cylJ (capDiskDens L μ g) s := by
          refine intervalIntegral.integral_mono_on ha
            (by have := IntervalIntegrable.sum F fun n _ => hci n
                rwa [Finset.sum_fn] at this)
            ((continuous_const.mul (continuous_cylJ hΦ)).intervalIntegrable _ _) fun s _ => ?_
          exact sum_le_hasSum F (fun n _ => cylDens_nonneg hμ g n s) (hasSum_cylDens hg L μ s)
      _ = (2 * π)⁻¹ * ∫ s in Ioc a S, cylJ (capDiskDens L μ g) s := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ha]
      _ ≤ (2 * π)⁻¹ * ∫ s in Iic S, cylJ (capDiskDens L μ g) s := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set (integrableOn_cylJ hΦ S)
            (Eventually.of_forall fun s => hJ0 s) Ioc_subset_Iic_self.eventuallyLE
      _ = (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
          rw [integral_Iic_eq_integral_Iio, integral_ball_eq hΦ hr0]
  have hlim : Tendsto (fun a => ∑ n ∈ F, (A n + err n a)) atBot (𝓝 (∑ n ∈ F, A n)) := by
    have := tendsto_finset_sum F fun n _ => (tendsto_const_nhds (x := A n)).add (herr n)
    simpa using this
  exact le_of_tendsto hlim (by filter_upwards [eventually_le_atBot S] with a ha using hbound a ha)

/-- The per-mode trace identity: `capDiskEntry β n |γ_r(g)ₙ|² = ¼(β n − ν)|e^{S/2} cm(S)|²`. -/
theorem capDiskEntry_capCoord (hr0 : 0 < r) (β : ℤ → ℝ) (g : ℂ → ℂ) (n : ℤ) :
    capDiskEntry β n * ‖capCoord r g n‖ ^ 2 =
      1 / 4 * (β n - ((n : ℝ) + 1 / 2)) *
        ‖(Real.exp (Real.log r / 2) : ℂ) * cm g n (Real.log r)‖ ^ 2 := by
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hr2 : (r ^ (1 / 2 : ℝ)) ^ 2 = r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have he : Real.exp (Real.log r / 2) ^ 2 = r := by
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (Real.log r / 2) = Real.log r by push_cast; ring,
      Real.exp_log hr0]
  have hE : capDiskEntry β n * traceWeight ((n : ℝ) + 1 / 2) =
      1 / 4 * (β n - ((n : ℝ) + 1 / 2)) := by
    rw [capDiskEntry, div_mul_cancel₀ _ hw.ne']
  rw [capCoord, show circleCoeff r g n = cm g n (Real.log r) from rfl, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), capFactor, mul_pow, mul_pow, sq_abs,
    mul_pow, Real.sq_sqrt hw.le, hr2, he, ← hE]
  ring

/-- **The chart lower bound.** -/
theorem chart_lower (hμ : 0 ≤ μ) (hr : Real.sqrt 2 * capRadius L < r) {g : ℂ → ℂ}
    (hg : ContDiff ℝ 1 g) {V : ℝ}
    (hV : HasSum (fun n => capDiskEntry
      (capModeSolutions (capRadius_pos L) hμ (Real.log r)).cutDtN n * ‖capCoord r g n‖ ^ 2) V) :
    2 * π * V ≤ ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
  have hr0 : 0 < r := (sqrt_two_mul_capRadius_pos L).trans hr
  have h : V ≤ (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
    rw [← hV.tsum_eq]
    refine hV.summable.tsum_le_of_sum_le fun F => ?_
    simp only [capDiskEntry_capCoord hr0]
    exact chart_lower_finset hμ hr hg F
  have hpi : 0 < 2 * π := by positivity
  calc 2 * π * V ≤ 2 * π * ((2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z) :=
        mul_le_mul_of_nonneg_left h hpi.le
    _ = _ := by field_simp

/-- The cap-pair energy-plus-mass of one chart as a disk integral of `capDiskDens`. -/
theorem wPair_add_eq_integral {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    wPair (matchedWq L) r (localDbar g) (localDbar g) + μ * wPair (matchedWm L) r g g =
      ∫ z in ball (0 : ℂ) r, capDiskDens L μ g z := by
  have hd : Continuous (localDbar g) :=
    dbarCoefficient.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have i1 : IntegrableOn (fun z => matchedWq L z * ‖localDbar g z‖ ^ 2) (ball (0 : ℂ) r) :=
    (((continuous_matchedWq L).mul (hd.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have i2 : IntegrableOn (fun z => matchedWm L z * ‖g z‖ ^ 2) (ball (0 : ℂ) r) :=
    (((continuous_matchedWm L).mul (hg.continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [wPair_self, wPair_self, ← integral_const_mul, ← integral_add i1 (i2.const_mul μ)]
  rfl

end Chart

/-! ### The cap pair -/

section Pair

variable {L μ r₁ r₂ : ℝ}

theorem pos_of_lt (h : Real.sqrt 2 * capRadius L < r₁) : 0 < r₁ :=
  (sqrt_two_mul_capRadius_pos L).trans h

theorem capTrace_down {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    (Realify.down (Realify.up (capTrace hr g hg) : CircleTraceSpace) :
      lp (fun _ : ℤ => ℂ) 2) n = capCoord r g n := rfl

/-- **The lower bound for the cap pair on smooth pairs.** -/
theorem capPair_lower (hμ : 0 < μ) (h₁ : Real.sqrt 2 * capRadius L < r₁)
    (h₂ : Real.sqrt 2 * capRadius L < r₂) (x : capPre) :
    ⟪capDiskOp₂ (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁))
        (capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂))
        (capγ (pos_of_lt h₁) (pos_of_lt h₂) x),
      capγ (pos_of_lt h₁) (pos_of_lt h₂) x⟫_ℝ ≤
      capQb (matchedWq L) r₁ r₂ x x + μ * capMb (matchedWm L) r₁ r₂ x x := by
  set C₁ := capModeSolutions (capRadius_pos L) hμ.le (Real.log r₁)
  set C₂ := capModeSolutions (capRadius_pos L) hμ.le (Real.log r₂)
  obtain ⟨K₁, hK₁⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₁) C₁
  obtain ⟨K₂, hK₂⟩ := abs_capDiskEntry_le (capRadius_pos L) hμ (log_sqrt_two_lt h₂) C₂
  rw [inner_capDiskOp₂]
  have e1 := hasSum_inner_map_lpMul hK₁ (capγ (pos_of_lt h₁) (pos_of_lt h₂) x).fst
  have e2 := hasSum_inner_map_lpMul hK₂ (capγ (pos_of_lt h₁) (pos_of_lt h₂) x).snd
  have l1 := chart_lower hμ.le h₁ ((capPre_fst x).of_le (by exact_mod_cast le_top)) e1
  have l2 := chart_lower hμ.le h₂ ((capPre_snd x).of_le (by exact_mod_cast le_top)) e2
  have w1 := wPair_add_eq_integral (L := L) (μ := μ)
    ((capPre_fst x).of_le (by exact_mod_cast le_top)) r₁
  have w2 := wPair_add_eq_integral (L := L) (μ := μ)
    ((capPre_snd x).of_le (by exact_mod_cast le_top)) r₂
  unfold capQb capMb
  rw [mul_add]
  linarith

end Pair

end ArithCoh.Jorgenson.Gluing.CappedInputs
