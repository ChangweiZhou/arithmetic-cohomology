import FaltingsArakelovAdmissibleOmegaCalculus
import RequestProject.Analysis.PlanarElliptic.RadialMeanValue

/-! # MDR, analytic part: separately harmonic and jointly continuous implies smooth

Pure plane analysis, nothing about curves.

* `arakelovSeparatelyHarmonic_contDiffOn`: a continuous `h : ℂ × ℂ → ℝ` that is harmonic in each
  variable separately on a bidisc `B(a, R) × B(b, R)` is `C^∞` on `B(a, R/4) × B(b, R/4)`.
  Proof: the mean value property against the radial mollifier `ρ_δ` (`δ = R/4`,
  `convolution_mollifier_eq_of_harmonic`) in each variable, plus Fubini, gives
  `h = (ρ_δ ⊗ ρ_δ) ⋆ h` on the small bidisc, and a convolution with a smooth compactly supported
  kernel is smooth (`HasCompactSupport.contDiff_convolution_left`). No Weyl lemma is needed.
* `arakelovSymmetricSlices_contDiffOn`: let `K` be symmetric and jointly continuous on `N × N`,
  with every slice `K(z, ·)` smooth on `N` and `Δ K(z, ·) = c` independent of `z`. Then `K` is
  `C^∞` on `N × N`. (Subtract `K(z₁, w) + K(z, z₁)`, which is separately harmonic, then use the
  previous result.)
-/
noncomputable section
set_option autoImplicit false
open Filter Metric Set MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff Convolution
namespace ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.PlanarElliptic ArithCoh.Archimedean

/-! ### The radial retraction onto a closed disc -/

/-- The radial retraction of `ℂ` onto `closedBall b R`. -/
def arakelovBallRetract (b : ℂ) (R : ℝ) (u : ℂ) : ℂ :=
  if ‖u - b‖ ≤ R then u else b + ((R / ‖u - b‖ : ℝ) : ℂ) * (u - b)

theorem arakelovBallRetract_of_mem {b : ℂ} {R : ℝ} {u : ℂ} (hu : u ∈ closedBall b R) :
    arakelovBallRetract b R u = u := by
  rw [mem_closedBall, dist_eq_norm] at hu
  simp [arakelovBallRetract, hu]

theorem arakelovBallRetract_mem {b : ℂ} {R : ℝ} (hR : 0 ≤ R) (u : ℂ) :
    arakelovBallRetract b R u ∈ closedBall b R := by
  unfold arakelovBallRetract
  split_ifs with h
  · rwa [mem_closedBall, dist_eq_norm]
  · push_neg at h
    have hpos : 0 < ‖u - b‖ := hR.trans_lt h
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hpos.le), div_mul_cancel₀ _ hpos.ne']

theorem arakelovBallRetract_continuous {b : ℂ} {R : ℝ} (hR : 0 < R) :
    Continuous (arakelovBallRetract b R) := by
  have hn : Continuous fun u : ℂ => ‖u - b‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  unfold arakelovBallRetract
  refine continuous_if_le hn continuous_const continuousOn_id ?_ ?_
  · refine continuousOn_const.add (ContinuousOn.mul ?_ (continuous_id.sub continuous_const).continuousOn)
    refine Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.div hn.continuousOn ?_)
    intro u hu
    simp only [mem_setOf_eq] at hu
    exact (hR.trans_le hu).ne'
  · intro u hu
    simp only at hu
    rw [hu, div_self hR.ne']
    simp

/-! ### Laplacian bookkeeping -/

theorem arakelovLaplacian_const (k : ℝ) (y : ℂ) : Laplacian.laplacian (fun _ : ℂ => k) y = 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_const_of_ne (two_ne_zero)]

/-- `f₁ - f₂ - k` is harmonic at `w` when `Δ f₁ = Δ f₂` near `w`. -/
theorem arakelovHarmonicAt_sub_sub {f₁ f₂ : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) {w : ℂ}
    (hw : w ∈ U) (h₁ : ∀ y ∈ U, ContDiffAt ℝ 2 f₁ y) (h₂ : ∀ y ∈ U, ContDiffAt ℝ 2 f₂ y)
    (hΔ : ∀ y ∈ U, Laplacian.laplacian f₁ y = Laplacian.laplacian f₂ y) (k : ℝ) :
    HarmonicAt (fun y => f₁ y - f₂ y - k) w := by
  refine ⟨((h₁ w hw).sub (h₂ w hw)).sub contDiffAt_const, ?_⟩
  filter_upwards [hU.mem_nhds hw] with y hy
  have hfun : (fun y => f₁ y - f₂ y - k) = (f₁ + (-1 : ℝ) • f₂) + fun _ => -k := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc2 : ContDiffAt ℝ 2 ((-1 : ℝ) • f₂) y := (h₂ y hy).const_smul (-1 : ℝ)
  have hc : ContDiffAt ℝ 2 (f₁ + (-1 : ℝ) • f₂) y := (h₁ y hy).add hc2
  rw [hfun, hc.laplacian_add contDiffAt_const, arakelovLaplacian_const, add_zero,
    (h₁ y hy).laplacian_add hc2, laplacian_smul _ (h₂ y hy), hΔ y hy]
  simp

/-! ### The mean value property in the form used below -/

theorem arakelovMollifier_mean {H : ℂ → ℝ} (hHc : Continuous H) {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hH : HarmonicOnNhd H (closedBall x δ)) :
    ∫ t, mollifier δ t * H (x - t) = H x := by
  have h := convolution_mollifier_eq_of_harmonic hHc hδ hH
  rw [convolution_eq_swap] at h
  simp only [lsmul_apply, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext t
  ring

/-! ### Separately harmonic and continuous implies smooth -/

/-- **Separately harmonic + jointly continuous ⇒ `C^∞`** (on a smaller bidisc). -/
theorem arakelovSeparatelyHarmonic_contDiffOn {h : ℂ × ℂ → ℝ} (hc : Continuous h) {a b : ℂ}
    {R : ℝ} (hR : 0 < R)
    (h₁ : ∀ z ∈ ball a R, HarmonicOnNhd (fun w => h (z, w)) (ball b R))
    (h₂ : ∀ w ∈ ball b R, HarmonicOnNhd (fun z => h (z, w)) (ball a R)) :
    ContDiffOn ℝ ∞ h (ball a (R / 4) ×ˢ ball b (R / 4)) := by
  set δ := R / 4 with hδdef
  have hδ : 0 < δ := by positivity
  let κ : ℂ × ℂ → ℝ := fun q => mollifier δ q.1 * mollifier δ q.2
  have hκ : ContDiff ℝ ∞ κ :=
    (mollifier_contDiff.comp contDiff_fst).mul (mollifier_contDiff.comp contDiff_snd)
  have hκc : HasCompactSupport κ := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : ℂ) δ).prod
      (isCompact_closedBall (0 : ℂ) δ)) ?_
    intro q hq
    simp only [mem_prod, mem_closedBall, dist_zero_right, not_and_or, not_le] at hq
    rcases hq with hq | hq
    · simp [κ, mollifier_eq_zero hδ hq.le]
    · simp [κ, mollifier_eq_zero hδ hq.le]
  haveI : (volume : Measure (ℂ × ℂ)).IsAddLeftInvariant :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsAddLeftInvariant
  haveI : (volume : Measure (ℂ × ℂ)).IsNegInvariant :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℂ)).IsNegInvariant
  have hF : ContDiff ℝ ∞ (κ ⋆[lsmul ℝ ℝ, volume] h) :=
    hκc.contDiff_convolution_left (lsmul ℝ ℝ) hκ hc.locallyIntegrable
  refine hF.contDiffOn.congr ?_
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  have hzR : z ∈ ball a R := ball_subset_ball (by linarith) hz
  have hwR : w ∈ ball b R := ball_subset_ball (by linarith) hw
  have hsub : ∀ {c y : ℂ}, y ∈ ball c δ → closedBall y δ ⊆ ball c R := by
    intro c y hy u hu
    rw [mem_ball, dist_eq_norm] at hy ⊢
    rw [mem_closedBall, dist_eq_norm] at hu
    calc ‖u - c‖ = ‖(u - y) + (y - c)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖u - y‖ + ‖y - c‖ := norm_add_le _ _
      _ < R := by linarith
  have hinner : ∀ u : ℂ, (∫ v, κ (u, v) * h ((z, w) - (u, v))) =
      mollifier δ u * h (z - u, w) := by
    intro u
    have hfun : (fun v => κ (u, v) * h ((z, w) - (u, v))) =
        fun v => mollifier δ u * (mollifier δ v * h (z - u, w - v)) := by
      funext v
      simp only [κ, Prod.mk_sub_mk]
      ring
    rw [hfun, integral_const_mul]
    by_cases hu : ‖u‖ < δ
    · congr 1
      have hzu : z - u ∈ ball a R := by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - u - a‖ = ‖(z - a) - u‖ := by rw [sub_right_comm]
          _ ≤ ‖z - a‖ + ‖u‖ := norm_sub_le _ _
          _ < R := by linarith
      exact arakelovMollifier_mean (H := fun v => h (z - u, v))
        (hc.comp (continuous_const.prodMk continuous_id)) hδ ((h₁ _ hzu).mono (hsub hw))
    · rw [mollifier_eq_zero hδ (not_lt.mp hu), zero_mul, zero_mul]
  have hint : Integrable (fun q : ℂ × ℂ => κ q * h ((z, w) - q)) (volume.prod volume) :=
    (hκ.continuous.mul (hc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      hκc.mul_right
  show h (z, w) = (κ ⋆[lsmul ℝ ℝ, volume] h) (z, w)
  symm
  rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl, integral_prod _ hint]
  refine (integral_congr_ae (Eventually.of_forall hinner)).trans ?_
  exact arakelovMollifier_mean (H := fun u => h (u, w))
    (hc.comp (continuous_id.prodMk continuous_const)) hδ ((h₂ w hwR).mono (hsub hz))

/-- **Symmetric kernels with smooth slices of `z`-independent Laplacian are smooth.** -/
theorem arakelovSymmetricSlices_contDiffOn {N : Set ℂ} (hN : IsOpen N) {K : ℂ × ℂ → ℝ}
    {c : ℂ → ℂ} (hKc : ContinuousOn K (N ×ˢ N))
    (hsymm : ∀ z ∈ N, ∀ w ∈ N, K (z, w) = K (w, z))
    (hslice : ∀ z ∈ N, ∀ w ∈ N, ContDiffAt ℝ ∞ (fun η => K (z, η)) w)
    (hΔ : ∀ z ∈ N, ∀ w ∈ N, localEuclideanLaplacian (fun η => (K (z, η) : ℂ)) w = c w) :
    ContDiffOn ℝ ∞ K (N ×ˢ N) := by
  rintro ⟨z₁, w₁⟩ ⟨hz₁, hw₁⟩
  refine ContDiffAt.contDiffWithinAt ?_
  -- the real Laplacians of the slices agree
  have hs2 : ∀ z ∈ N, ∀ y ∈ N, ContDiffAt ℝ 2 (fun η => K (z, η)) y := fun z hz y hy =>
    (hslice z hz y hy).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hΔr : ∀ z ∈ N, ∀ z' ∈ N, ∀ y ∈ N,
      Laplacian.laplacian (fun η => K (z, η)) y = Laplacian.laplacian (fun η => K (z', η)) y := by
    intro z hz z' hz' y hy
    have h1 := arakelovLaplacian_ofReal (hs2 z hz y hy)
    have h2 := arakelovLaplacian_ofReal (hs2 z' hz' y hy)
    rw [hΔ z hz y hy] at h1
    rw [hΔ z' hz' y hy] at h2
    exact_mod_cast h1.symm.trans h2
  -- the separately harmonic part
  let k : ℂ × ℂ → ℝ := fun p => K p - K (z₁, p.2) - K (p.1, z₁)
  have hkw : ∀ z ∈ N, HarmonicOnNhd (fun y => k (z, y)) N := by
    intro z hz y hy
    exact arakelovHarmonicAt_sub_sub hN hy (hs2 z hz) (hs2 z₁ hz₁)
      (fun y' hy' => hΔr z hz z₁ hz₁ y' hy') (K (z, z₁))
  have hkz : ∀ w ∈ N, HarmonicOnNhd (fun y => k (y, w)) N := by
    intro w hw y hy
    have hev : (fun y => k (y, w)) =ᶠ[𝓝 y] fun y => K (w, y) - K (z₁, y) - K (z₁, w) := by
      filter_upwards [hN.mem_nhds hy] with y' hy'
      simp only [k]
      rw [hsymm y' hy' w hw, hsymm y' hy' z₁ hz₁]
      ring
    rw [harmonicAt_congr_nhds hev]
    exact arakelovHarmonicAt_sub_sub hN hy (hs2 w hw) (hs2 z₁ hz₁)
      (fun y' hy' => hΔr w hw z₁ hz₁ y' hy') (K (z₁, w))
  -- a closed bidisc inside `N × N`
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp hN z₁ hz₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp hN w₁ hw₁
  set R := min ε₁ ε₂ / 2 with hRdef
  have hR : 0 < R := by positivity
  have hRε₁ : closedBall z₁ R ⊆ N :=
    (closedBall_subset_ball (by rw [hRdef]; linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₁
  have hRε₂ : closedBall w₁ R ⊆ N :=
    (closedBall_subset_ball (by rw [hRdef]; linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂])).trans hb₂
  have hkc : ContinuousOn k (N ×ˢ N) := by
    refine (hKc.sub ?_).sub ?_
    · exact hKc.comp (continuous_const.prodMk continuous_snd).continuousOn
        (fun p hp => ⟨hz₁, hp.2⟩)
    · exact hKc.comp (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, hz₁⟩)
  let r : ℂ × ℂ → ℂ × ℂ := fun p => (arakelovBallRetract z₁ R p.1, arakelovBallRetract w₁ R p.2)
  have hr : Continuous r :=
    ((arakelovBallRetract_continuous hR).comp continuous_fst).prodMk
      ((arakelovBallRetract_continuous hR).comp continuous_snd)
  have hrN : ∀ p, r p ∈ N ×ˢ N := fun p =>
    ⟨hRε₁ (arakelovBallRetract_mem hR.le _), hRε₂ (arakelovBallRetract_mem hR.le _)⟩
  let k' : ℂ × ℂ → ℝ := k ∘ r
  have hk'c : Continuous k' := hkc.comp_continuous hr hrN
  have hk'eq : ∀ p ∈ closedBall z₁ R ×ˢ closedBall w₁ R, k' p = k p := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [k', r, Function.comp_apply, arakelovBallRetract_of_mem hu, arakelovBallRetract_of_mem hv]
  have h₁ : ∀ z ∈ ball z₁ R, HarmonicOnNhd (fun w => k' (z, w)) (ball w₁ R) := by
    intro z hz y hy
    have hev : (fun w => k' (z, w)) =ᶠ[𝓝 y] fun w => k (z, w) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      exact hk'eq (z, w) ⟨ball_subset_closedBall hz, ball_subset_closedBall hw⟩
    rw [harmonicAt_congr_nhds hev]
    exact hkw z (hRε₁ (ball_subset_closedBall hz)) y (hRε₂ (ball_subset_closedBall hy))
  have h₂ : ∀ w ∈ ball w₁ R, HarmonicOnNhd (fun z => k' (z, w)) (ball z₁ R) := by
    intro w hw y hy
    have hev : (fun z => k' (z, w)) =ᶠ[𝓝 y] fun z => k (z, w) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hk'eq (z, w) ⟨ball_subset_closedBall hz, ball_subset_closedBall hw⟩
    rw [harmonicAt_congr_nhds hev]
    exact hkz w (hRε₂ (ball_subset_closedBall hw)) y (hRε₁ (ball_subset_closedBall hy))
  have hk'd := arakelovSeparatelyHarmonic_contDiffOn hk'c hR h₁ h₂
  have hmem : ball z₁ (R / 4) ×ˢ ball w₁ (R / 4) ∈ 𝓝 (z₁, w₁) :=
    prod_mem_nhds (ball_mem_nhds _ (by positivity)) (ball_mem_nhds _ (by positivity))
  have hkd : ContDiffAt ℝ ∞ k (z₁, w₁) := by
    refine (hk'd.contDiffAt hmem).congr_of_eventuallyEq ?_
    filter_upwards [hmem] with p hp
    exact (hk'eq p ⟨ball_subset_closedBall (ball_subset_ball (by linarith) hp.1),
      ball_subset_closedBall (ball_subset_ball (by linarith) hp.2)⟩).symm
  -- reassemble `K`
  have hA : ContDiffAt ℝ ∞ ((fun η => K (z₁, η)) ∘ Prod.snd) (z₁, w₁) :=
    ContDiffAt.comp (z₁, w₁) (hslice z₁ hz₁ w₁ hw₁) contDiffAt_snd
  have hB0 : ContDiffAt ℝ ∞ (fun y => K (y, z₁)) z₁ := by
    refine (hslice z₁ hz₁ z₁ hz₁).congr_of_eventuallyEq ?_
    filter_upwards [hN.mem_nhds hz₁] with y hy
    exact hsymm y hy z₁ hz₁
  have hB : ContDiffAt ℝ ∞ ((fun y => K (y, z₁)) ∘ Prod.fst) (z₁, w₁) :=
    ContDiffAt.comp (z₁, w₁) hB0 contDiffAt_fst
  have hK : K = fun p => k p + K (z₁, p.2) + K (p.1, z₁) := by
    funext p
    simp only [k]
    ring
  rw [hK]
  exact (hkd.add hA).add hB

end ArithCoh.Faltings.RiemannRochConstruction
