module

public import RequestProject.Jorgenson.Gluing.CappedDensityChart

/-!
# Capped density, part 3: the local `H¹₀` density of the cap pair (T5, capped side)

**`capLocalDense`**: `CapLocalDense` holds for **all** continuous nonnegative weights and radii
`0 < rᵢ ≤ 1` (no hypothesis on the weights beyond continuity: they are bounded on the closed disks,
and on an annulus `rᵢ/4 < |z| ≤ rᵢ` bounded by multiples of the flat weights `|z|`, `|z|⁻¹`).

Route, for one disk of radius `r` and a smooth `g`:

* `diskCut r`: a smooth radial cutoff, `0` on `|z| ≤ r/2` and `1` on `|z| ≥ 3r/4`; `(1 − χ) g` is
  supported in the open disk;
* `χ g` lives on the annulus `a = r/4 ≤ |z| ≤ r`, i.e. in `cylSub ½ L` (`cfSub`), with traces
  `(0, capTrace r g)`; by `exists_smooth_finSynth_near_trace` it is within `2 D_L ‖capTrace r g‖ + η`
  of a smooth finite synthesis `y` supported inside the cylinder, whose chart function
  `h = annTest (log a) s ψ` is smooth with compact support in the open annulus;
* the weighted disk energies of `χ g − h` are bounded by the flat annulus energies
  (`wPair_dbar_le`, `wPair_mass_le`), i.e. by `‖ΦVa (cfSub (χ g − h))‖² = ‖ΦVa p − ΦVa y‖²`
  (`ΦVa_eq_of_fst`, `cylFrame_annTest`) — `exists_disk_approx`;
* `(1 − χ) g + h` is supported in `|z| < r`; for a zero-trace `w` approximated by `gΦV x`, the
  pair of these is within `C · ‖w − gΦV x‖` of `w` (`‖capγ x‖ ≤ ‖w − gΦV x‖`, `norm_gγ_le`).

Consequently `hδ_nsFibres_matched_capped`: `hδ_nsFibres_matched_local` **without** `hloc`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology Manifold
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.Gluing.KerForm
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

/-! ### The radial cutoff -/

section Cut

/-- The radial cutoff: `0` on `|z| ≤ r/2`, `1` on `|z| ≥ 3r/4`. -/
def diskCut (r : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition ((‖z‖ ^ 2 - (r / 2) ^ 2) / ((3 * r / 4) ^ 2 - (r / 2) ^ 2))

theorem contDiff_diskCut (r : ℝ) : ContDiff ℝ ∞ (diskCut r) :=
  Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

theorem diskCut_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r / 2) : diskCut r z = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) (by nlinarith))

theorem diskCut_one {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : 3 * r / 4 ≤ ‖z‖) : diskCut r z = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by nlinarith)]; nlinarith)

theorem tsupport_subset_ball_of {f : ℂ → ℂ} {ρ r : ℝ} (hρ : ρ < r)
    (hv : ∀ z, ρ ≤ ‖z‖ → f z = 0) : tsupport f ⊆ ball 0 r := by
  refine (closure_minimal (fun z hz => ?_) isClosed_closedBall).trans (closedBall_subset_ball hρ)
  rw [mem_closedBall, dist_zero_right]
  by_contra hc
  push_neg at hc
  exact hz (hv z hc.le)

end Cut

/-! ### One disk -/

section Disk

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z)

theorem exists_weight_bound {w : ℂ → ℝ} (hw : Continuous w) {r : ℝ} (hr : 0 < r) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ z ∈ closedBall (0 : ℂ) r, w z ≤ W := by
  obtain ⟨W, hW⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hw.continuousOn
  exact ⟨W, (norm_nonneg _).trans (hW 0 (mem_closedBall_self hr.le)),
    fun z hz => (le_abs_self _).trans (hW z hz)⟩

/-- The cut-off function `χ g`. -/
def cutMul (r : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ := (diskCut r z : ℂ) * g z

theorem contDiff_cutMul (r : ℝ) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (cutMul r g) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_diskCut r)).mul hg

theorem cutMul_eq_zero {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    cutMul r g z = 0 := by
  rw [cutMul, diskCut_zero hr hz, Complex.ofReal_zero, zero_mul]

theorem cutMul_eq_self {r : ℝ} (hr : 0 < r) (g : ℂ → ℂ) {z : ℂ} (hz : 3 * r / 4 ≤ ‖z‖) :
    cutMul r g z = g z := by
  rw [cutMul, diskCut_one hr hz, Complex.ofReal_one, one_mul]

theorem capTrace_cutMul {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) :
    capTrace hr (cutMul r g) (contDiff_cutMul r hg) = capTrace hr g hg := by
  refine lp.ext (funext fun n => ?_)
  change capCoord r (cutMul r g) n = capCoord r g n
  unfold capCoord
  rw [circleCoeff_congr (G := g) (fun θ =>
    cutMul_eq_self hr g (by rw [norm_cyl_log hr θ]; linarith)) n]

theorem cfSub_fst_apply {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F) {a r : ℝ} (har : a ≤ r) (ha : 0 < a)
    (t θ : ℝ) : (cfSub hF a r har ha : CylTriple).1 t θ = cylFrame (1 / 2) F (t + Real.log a) θ :=
  rfl

/-- **The triple of `χ g − h` is the difference `p − y`** (`h` the chart function of `y`). -/
theorem ΦVa_cfSub_sub_annTest {G : ℂ → ℂ} (hG : ContDiff ℝ ∞ G) {a r : ℝ} (har : a ≤ r)
    (ha : 0 < a) {s : Finset ℤ} {ψ : ℤ → ℝ → ℂ}
    (hh : ContDiff ℝ ∞ (annTest (Real.log a) s ψ))
    (Y : cylSub (1 / 2) (Real.log r - Real.log a))
    (hY : (Y : CylTriple) = finSynth (1 / 2) s ψ (fun n => deriv (ψ n))) :
    ΦVa _ _ (cfSub (hG.sub hh) a r har ha) = ΦVa _ _ (cfSub hG a r har ha) - ΦVa _ _ Y := by
  rw [← map_sub]
  refine ΦVa_eq_of_fst (sub_nonneg.mpr (Real.log_le_log ha har)) _ _ fun t θ => ?_
  rw [cfSub_fst_apply, Submodule.coe_sub, Prod.fst_sub, Pi.sub_apply, Pi.sub_apply,
    cfSub_fst_apply, hY]
  change _ = _ - ∑ n ∈ s, twChar (1 / 2) n θ * ψ n t
  rw [← cylFrame_annTest (Real.log a) s ψ t θ]
  simp only [cylFrame, mul_sub]

include hcq hcm in
/-- **The energy bound of one disk** from the cylinder norm of the annulus triple. -/
theorem disk_energy_le {r a a' Wq Wm B : ℝ} (ha : 0 < a) (har : a ≤ r) (haa : a < a')
    (hWq0 : 0 ≤ Wq) (hWq : ∀ z ∈ closedBall (0 : ℂ) r, wq z ≤ Wq)
    (hWm0 : 0 ≤ Wm) (hWm : ∀ z ∈ closedBall (0 : ℂ) r, wm z ≤ Wm)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfv : ∀ z, ‖z‖ < a' → f z = 0)
    (hB : ‖ΦVa _ _ (cfSub hf a r har ha)‖ ≤ B) :
    wPair wq r (localDbar f) (localDbar f) + wPair wm r f f ≤ (Wq / a + Wm * r) * B ^ 2 := by
  have e1 := wPair_dbar_le hcq hWq0 hWq hf ha haa hfv
  have e2 := wPair_mass_le hcm hWm0 hWm hf ha haa hfv har
  rw [← qVa_cfSub hf ha har] at e1
  rw [← mVa_cfSub hf ha har] at e2
  set u := ΦVa _ _ (cfSub hf a r har ha)
  have hu := norm_sq_Va _ _ u
  have hq0 : 0 ≤ qVa _ _ u u := by rw [qVa_apply]; exact real_inner_self_nonneg
  have hm0 : 0 ≤ mVa _ _ u u := by rw [mVa_apply]; exact real_inner_self_nonneg
  have hγ0 := sq_nonneg ‖γVa _ _ u‖
  have hun2 : ‖u‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hA : 0 ≤ Wq / a := by positivity
  have hM : 0 ≤ Wm * r := by have := ha.le.trans har; positivity
  calc _ ≤ Wq / a * qVa _ _ u u + Wm * r * mVa _ _ u u := add_le_add e1 e2
    _ ≤ (Wq / a + Wm * r) * ‖u‖ ^ 2 := by rw [hu]; nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hun2 (add_nonneg hA hM)

include hcq hnq hcm hnm in
/-- **The one-disk approximation**: a smooth `g` is, up to weighted energy
`K (D ‖capTrace r g‖ + η)²`, a smooth function supported in `|z| < r`. -/
theorem exists_disk_approx {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ K D : ℝ, 0 ≤ K ∧ 0 ≤ D ∧ ∀ (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (η : ℝ), 0 < η →
      ∃ y : ℂ → ℂ, ContDiff ℝ ∞ y ∧ tsupport y ⊆ ball 0 r ∧
        wPair wq r (localDbar (g - y)) (localDbar (g - y)) + wPair wm r (g - y) (g - y) ≤
          K * (D * ‖capTrace hr g hg‖ + η) ^ 2 := by
  obtain ⟨Wq, hWq0, hWq⟩ := exists_weight_bound hcq hr
  obtain ⟨Wm, hWm0, hWm⟩ := exists_weight_bound hcm hr
  have ha : 0 < r / 4 := by positivity
  have har : r / 4 ≤ r := by linarith
  have hL : 0 < Real.log r - Real.log (r / 4) := sub_pos.2 (Real.log_lt_log ha (by linarith))
  refine ⟨Wq / (r / 4) + Wm * r, 2 * liftConst (Real.log r - Real.log (r / 4)), by positivity,
    by have := liftConst_nonneg (Real.log r - Real.log (r / 4)); positivity, ?_⟩
  intro g hg η hη
  have hG := contDiff_cutMul r hg
  obtain ⟨s, ψ, δ, hδ, hψs, hψ0, Y, hY, hpY⟩ :=
    exists_smooth_finSynth_near_trace hL (cfSub hG _ _ har ha) hη
  have hLc : Real.log r - Real.log (r / 4) + Real.log (r / 4) = Real.log r := by ring
  have hcL : Real.log r - Real.log (r / 4) + Real.log (r / 4) ≤ 0 := by
    rw [hLc]; exact Real.log_nonpos hr.le hr1
  have hh : ContDiff ℝ ∞ (annTest (Real.log (r / 4)) s ψ) := contDiff_annTest hcL hδ hψs hψ0
  have hf := hG.sub hh
  have hexpc : Real.exp (Real.log (r / 4)) = r / 4 := Real.exp_log ha
  refine ⟨g - (cutMul r g - annTest (Real.log (r / 4)) s ψ), hg.sub hf, ?_, ?_⟩
  · have hρ : max (3 * r / 4) (Real.exp (Real.log (r / 4) +
        (Real.log r - Real.log (r / 4) - δ))) < r := by
      refine max_lt (by linarith) ?_
      calc _ < Real.exp (Real.log r) := Real.exp_lt_exp.2 (by linarith)
        _ = r := Real.exp_log hr
    refine tsupport_subset_ball_of hρ fun z hz => ?_
    have h1 := cutMul_eq_self hr g ((le_max_left _ _).trans hz)
    have h2 : annTest (Real.log (r / 4)) s ψ z = 0 := annTest_eq_zero hcL hδ.le hψ0 fun hh' => by
      linarith [hh'.2, (le_max_right _ _).trans hz]
    simp [h1, h2]
  · have ha' : r / 4 < min (r / 2) (Real.exp (Real.log (r / 4) + δ)) := by
      refine lt_min (by linarith) ?_
      calc r / 4 = Real.exp (Real.log (r / 4)) := hexpc.symm
        _ < _ := Real.exp_lt_exp.2 (by linarith)
    have hfv : ∀ z, ‖z‖ < min (r / 2) (Real.exp (Real.log (r / 4) + δ)) →
        (cutMul r g - annTest (Real.log (r / 4)) s ψ) z = 0 := by
      intro z hz
      have h1 := cutMul_eq_zero hr g (le_of_lt (lt_of_lt_of_le hz (min_le_left _ _)))
      have h2 : annTest (Real.log (r / 4)) s ψ z = 0 := annTest_eq_zero hcL hδ.le hψ0 fun hh' => by
        linarith [hh'.1, lt_of_lt_of_le hz (min_le_right _ _)]
      simp [h1, h2]
    rw [sub_sub_cancel]
    refine disk_energy_le hcq hcm ha har ha' hWq0 hWq hWm0 hWm hf hfv ?_
    rw [ΦVa_cfSub_sub_annTest hG har ha hh Y hY]
    refine hpY.trans (le_of_eq ?_)
    rw [norm_γD_cfSub hG ha har hr fun z hz => cutMul_eq_zero hr g (by rw [hz]; linarith),
      capTrace_cutMul hr hg]

end Disk

/-! ### The local density -/

section Main

theorem norm_gγ_le {M B : Type*} [AddCommGroup M] [Module ℝ M] [NormedAddCommGroup B]
    [InnerProductSpace ℝ B] [CompleteSpace B] (qP mP : PosForm M) (γ : M →ₗ[ℝ] B)
    (u : GV qP mP γ) : ‖gγ qP mP γ u‖ ≤ ‖u‖ := by
  have h := norm_sq_GV qP mP γ u
  have h1 : 0 ≤ gQ qP mP γ u u := by rw [gQ_apply]; exact real_inner_self_nonneg
  have h2 : 0 ≤ gM qP mP γ u u := by rw [gM_apply]; exact real_inner_self_nonneg
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

variable {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)

theorem norm_capTrace_fst_le (x : capPre) :
    ‖capTrace hr₁ x.1.1 (capPre_fst x)‖ ≤ ‖capγ hr₁ hr₂ x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (capγ hr₁ hr₂ x)
  have e : ‖(capγ hr₁ hr₂ x).fst‖ = ‖capTrace hr₁ x.1.1 (capPre_fst x)‖ := rfl
  rw [e] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖(capγ hr₁ hr₂ x).snd‖])

theorem norm_capTrace_snd_le (x : capPre) :
    ‖capTrace hr₂ x.1.2 (capPre_snd x)‖ ≤ ‖capγ hr₁ hr₂ x‖ := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (capγ hr₁ hr₂ x)
  have e : ‖(capγ hr₁ hr₂ x).snd‖ = ‖capTrace hr₂ x.1.2 (capPre_snd x)‖ := rfl
  rw [e] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖(capγ hr₁ hr₂ x).fst‖])

theorem sq_bound_aux {K D t ε : ℝ} (hK : 0 ≤ K) (hD : 0 ≤ D) (ht : 0 ≤ t) (htε : t ≤ ε) :
    K * (D * t + ε) ^ 2 ≤ K * (D + 1) ^ 2 * ε ^ 2 := by
  have h1 : D * t + ε ≤ (D + 1) * ε := by nlinarith
  have h2 := pow_le_pow_left₀ (by nlinarith) h1 2
  calc K * (D * t + ε) ^ 2 ≤ K * ((D + 1) * ε) ^ 2 := mul_le_mul_of_nonneg_left h2 hK
    _ = _ := by ring

variable {wq wm : ℂ → ℝ} (hcq : Continuous wq) (hnq : ∀ z, 0 ≤ wq z) (hcm : Continuous wm)
  (hnm : ∀ z, 0 ≤ wm z)

theorem norm_sq_capPair_sub (x x' : capPre) (hx' : x' ∈ capSupp r₁ r₂) :
    ‖gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (x - x')‖ ^ 2 =
      (wPair wq r₁ (localDbar (x.1.1 - x'.1.1)) (localDbar (x.1.1 - x'.1.1)) +
        wPair wq r₂ (localDbar (x.1.2 - x'.1.2)) (localDbar (x.1.2 - x'.1.2))) +
      (wPair wm r₁ (x.1.1 - x'.1.1) (x.1.1 - x'.1.1) +
        wPair wm r₂ (x.1.2 - x'.1.2) (x.1.2 - x'.1.2)) + ‖capγ hr₁ hr₂ x‖ ^ 2 := by
  rw [norm_sq_gΦV, capQ_b, capM_b, map_sub, capγ_eq_zero_of_supp x' hx' hr₁ hr₂, sub_zero]
  rfl

/-- **The local `H¹₀` density of the cap pair** for all continuous nonnegative weights and radii
`0 < rᵢ ≤ 1`. -/
theorem capLocalDense (hr₁1 : r₁ ≤ 1) (hr₂1 : r₂ ≤ 1) :
    CapLocalDense hcq hnq hcm hnm hr₁ hr₂ := by
  obtain ⟨K₁, D₁, hK₁, hD₁, H₁⟩ := exists_disk_approx hcq hnq hcm hnm hr₁ hr₁1
  obtain ⟨K₂, D₂, hK₂, hD₂, H₂⟩ := exists_disk_approx hcq hnq hcm hnm hr₂ hr₂1
  intro w hw
  obtain ⟨A, hA⟩ : ∃ A, A = K₁ * (D₁ + 1) ^ 2 + K₂ * (D₂ + 1) ^ 2 + 1 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ε', hε'⟩ : ∃ ε', ε' = ε / (2 * (1 + Real.sqrt A)) := ⟨_, rfl⟩
  have hden : 0 < 2 * (1 + Real.sqrt A) := by positivity
  have hε'0 : 0 < ε' := by rw [hε']; exact div_pos hε hden
  obtain ⟨x, hx⟩ : ∃ x : capPre,
      ‖w - gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) x‖ < ε' := by
    obtain ⟨_, ⟨x, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp (gΦV_denseRange _ _ _ w) ε' hε'0
    exact ⟨x, by rwa [dist_eq_norm] at hd⟩
  have hγ : ‖capγ hr₁ hr₂ x‖ < ε' := by
    have := norm_gγ_le (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂)
      (w - gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) x)
    rw [map_sub, hw, zero_sub, norm_neg, gγ_ΦV] at this
    linarith
  obtain ⟨y₁, hy₁s, hy₁t, hy₁E⟩ := H₁ x.1.1 (capPre_fst x) ε' hε'0
  obtain ⟨y₂, hy₂s, hy₂t, hy₂E⟩ := H₂ x.1.2 (capPre_snd x) ε' hε'0
  let x' : capPre := ⟨(y₁, y₂), hy₁s, hy₂s⟩
  have hx' : x' ∈ capSupp r₁ r₂ := ⟨hy₁t, hy₂t⟩
  refine ⟨_, ⟨x', hx', rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have e1 := sq_bound_aux hK₁ hD₁ (norm_nonneg _) ((norm_capTrace_fst_le hr₁ hr₂ x).trans hγ.le)
  have e2 := sq_bound_aux hK₂ hD₂ (norm_nonneg _) ((norm_capTrace_snd_le hr₁ hr₂ x).trans hγ.le)
  have hg2 : ‖capγ hr₁ hr₂ x‖ ^ 2 ≤ ε' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hγ.le 2
  have hsq : ‖gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (x - x')‖ ^ 2 ≤
      A * ε' ^ 2 := by
    rw [norm_sq_capPair_sub hr₁ hr₂ hcq hnq hcm hnm x x' hx', hA]
    linarith
  have hn : ‖gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (x - x')‖ ≤
      Real.sqrt A * ε' := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε'0.le, ← Real.sqrt_mul hA0]
    exact Real.sqrt_le_sqrt hsq
  rw [show w - gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) x' =
      (w - gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) x) +
        gΦV (capQ r₁ r₂ hcq hnq) (capM r₁ r₂ hcm hnm) (capγ hr₁ hr₂) (x - x') by
    rw [map_sub]; abel]
  have hs0 := Real.sqrt_nonneg A
  have h3 : ε' * (1 + Real.sqrt A) = ε / 2 := by rw [hε']; field_simp
  refine (norm_add_le _ _).trans_lt ?_
  have h4 : ε' + Real.sqrt A * ε' = ε / 2 := by rw [← h3]; ring
  linarith

end Main

/-! ### `hδ` without the local density hypothesis -/

section Hδ

open ArithCoh.Jorgenson.Gluing.DirichletCancel ArithCoh.Jorgenson.Gluing.SpectralInputs
open ArithCoh.Jorgenson.Gluing.DirichletConcrete ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [ChartedSpace ℂ X₁]
  [IsManifold complexModel ∞ X₁] [CompactSpace X₁]
  (B₁ : BaseCharts X₁) (τ₁ : Parameter) (S₁ : FiniteHolAtlas X₁) (P₁ : SpinAtlas S₁)
  (e₁₁ e₂₁ : S₁.ι) (he₁₁ : S₁.chart e₁₁ = B₁.first) (he₂₁ : S₁.chart e₂₁ = B₁.second)
  (hcharts₁ : ∀ i, S₁.chart i ∈ complexGroupoid.maximalAtlas X₁)
  (A₁ : AtlasMetric (baseMetricChart (X := X₁)))
  (Pt₁ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁))
  (Pc₁ : ComplexFibreFiniteFramePartition (spinLineAtlas P₁))
variable {X₀ : Type} [TopologicalSpace X₀] [T2Space X₀] [ChartedSpace ℂ X₀]
  [IsManifold complexModel ∞ X₀] [CompactSpace X₀]
  (B₀ : BaseCharts X₀) (τ₀ : Parameter) (S₀ : FiniteHolAtlas X₀) (P₀ : SpinAtlas S₀)
  (e₁₀ e₂₀ : S₀.ι) (he₁₀ : S₀.chart e₁₀ = B₀.first) (he₂₀ : S₀.chart e₂₀ = B₀.second)
  (hcharts₀ : ∀ i, S₀.chart i ∈ complexGroupoid.maximalAtlas X₀)
  (A₀ : AtlasMetric (baseMetricChart (X := X₀)))
  (Pt₀ : ComplexFibreFiniteFramePartition
    (plumbingSpinLineAtlas B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀))
  (Pc₀ : ComplexFibreFiniteFramePartition (spinLineAtlas P₀))
variable {ρ₁ ρ₂ : ℝ} (h₁₁ : 4 * ‖τ₁.value‖ < ρ₁) (h₁₀ : 4 * ‖τ₀.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂)
  (h₂ : ρ₂ < 1 / 4)
variable (L : ℝ) {r₁ r₂ : ℝ}
  (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
  (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4)

include k₁' k₂' in
/-- **The local cap density for the matched weights** (no hypotheses). -/
theorem matchedCapLocalDense :
    CapLocalDense (continuous_matchedWq L) (matchedWq_nonneg L) (continuous_matchedWm L)
      (matchedWm_nonneg L) (pos_of_matched L k₁) (pos_of_matched L k₂) :=
  capLocalDense _ _ _ _ _ _ (by linarith) (by linarith)

/-- **`hδ` for two NS fibres and their matched capped bases without the local density
hypothesis** (`hδ_nsFibres_matched_local` with `hloc` discharged by `matchedCapLocalDense`).
Residual inputs: the outside densities `hDo₁`, `hDo₀`, the capped spectral inputs and the exterior
isometries. -/
theorem hδ_nsFibres_matched_capped {s : ℝ} (hs : 0 < s)
    (Sf₁ : KreinSpectralInputs (nsForm B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      s hs)
    (Sf₀ : KreinSpectralInputs (nsForm B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      s hs)
    (hDo₁ : OutsideDense
      (matchedCapRestrData B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (hDo₀ : OutsideDense
      (matchedCapRestrData B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀))
    (Sc₁ : KreinSpectralInputs
      (matchedCapForm B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁) s hs)
    (Sc₀ : KreinSpectralInputs
      (matchedCapForm B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀) s hs)
    (IX₁ : KerIso (nsOutside B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ h₁₁ h₁₂ h₂)
      (matchedCapOutside B₁ S₁ hcharts₁ A₁ e₁₁ e₂₁ he₁₁ he₂₁ P₁ L k₁ k₁' k₂ k₂' Pc₁))
    (IX₀ : KerIso (nsOutside B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ h₁₀ h₁₂ h₂)
      (matchedCapOutside B₀ S₀ hcharts₀ A₀ e₁₀ e₂₀ he₁₀ he₂₀ P₀ L k₁ k₁' k₂ k₂' Pc₀)) :
    ∀ t, 0 < t → spectralTrace Sf₁.m t - spectralTrace Sf₀.m t - spectralTrace Sc₁.m t +
      spectralTrace Sc₀.m t = 0 :=
  hδ_nsFibres_matched_local B₁ τ₁ S₁ P₁ e₁₁ e₂₁ he₁₁ he₂₁ hcharts₁ A₁ Pt₁ Pc₁
    B₀ τ₀ S₀ P₀ e₁₀ e₂₀ he₁₀ he₂₀ hcharts₀ A₀ Pt₀ Pc₀ h₁₁ h₁₀ h₁₂ h₂ L k₁ k₁' k₂ k₂' hs Sf₁ Sf₀
    (matchedCapLocalDense L k₁ k₁' k₂ k₂') hDo₁ hDo₀ Sc₁ Sc₀ IX₁ IX₀

end Hδ

end ArithCoh.Jorgenson.Gluing.CappedSplit
