module

public import RequestProject.Jorgenson.ModelHeat.HyperbolicPeriodization

/-!
# The conjugated hyperbolic family and its parabolic limit: uniform lattice counting

To compare `Γ_ℓ` with the parabolic group `Γ₀ = ⟨z ↦ z + 1⟩` as `ℓ → 0`, we conjugate
`z ↦ e^ℓ z` so that its fixed points move to `±2/ℓ`. The conjugated generator is

  `γ_ℓ^n = [[cosh(nℓ/2), (2/ℓ) sinh(nℓ/2)], [(ℓ/2) sinh(nℓ/2), cosh(nℓ/2)]] ∈ SL(2, ℝ)`

(`conjGen ℓ n`; the upper-right entry is written `n · sinhc(nℓ/2)` so that the family is
continuous at `ℓ = 0`, where `γ_0^n = [[1, n], [0, 1]]` is the parabolic translation,
`conjGen_zero_left_smul`). `conjGen_smul_conj` (in `CollarLimit.lean`) identifies
`γ_ℓ^n = Q_ℓ ∘ (z ↦ e^{nℓ} z) ∘ Q_ℓ⁻¹` for an explicit `Q_ℓ ∈ SL(2, ℝ)`.

Main results here.
* `cosh_dist_moebius`: `cosh d(z, g w) = 1 + |(cw+d) z - (aw+b)|² / (2 Im z Im w)`.
* `lattice_lower` (**uniform lattice-point counting**): for `0 ≤ ℓ`, `ℓR ≤ 1/4`, `|z|, |w| ≤ R`,
  `|(cw+d)z - (aw+b)| ≥ |n|/2 - |z - w|` for `γ_ℓ^n`, uniformly in `ℓ`; hence
  `cosh d(z, γ_ℓ^n w) ≳ n²` uniformly in `ℓ` (`inv_cosh_le_latticeWeight`).
* `conjKernel ℓ t z w = Σ_n K_h(t, d(z, γ_ℓ^n w))` and `parKernel t z w = Σ_n K_h(t, d(z, w+n))`
  (`conjKernel_zero : conjKernel 0 = parKernel`), absolutely convergent with the bound
  `conjKernel_le`, uniform in `ℓ ∈ [0, 1/(4R)]`.
* `conjKernel_sub_le` (**near-diagonal small-time estimate, uniform in ℓ**): for `|z|, |w| ≤ R`
  (both points bounded) and `|z - w| ≤ 1/4`,
  `0 ≤ K_ℓ(t,z,w) - K_h(t, d(z,w)) ≤ e^{-t/4} e^{2t} e^{-δ_R²/(8t)}/(4πt) · Σ_n w_R(n)`,
  `δ_R = log(1 + 1/(32R²))`; in particular, combined with `heatKernel_le`,
  `K_ℓ(t,z,w) ≤ e^{-t/4} e^{-d(z,w)²/(4t)}/(4πt) + O_R(t^{-1} e^{-δ_R²/(8t)})` for `t ≤ 1`.
  This is the scalar model of the paper's **unnumbered** estimate on p. 26,
  `K_{hyp,A_ℓ} - K_{hyp,A_0} = O(e^{-a/t})` uniformly in ℓ: apply it at `ℓ` and at `0` and
  subtract. It is **not** the paper's (4.14), which is the off-diagonal bound
  `K_{hyp,A_ℓ}(x,y,t) = O(e^{-d_hyp(x,y)²/4t})` as `d_hyp(x,y) → ∞`. It is also weaker than the
  printed statement: the paper needs only one point away from the developing cusp, while here
  both `z` and `w` lie in the ball of radius `R`.
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

/-! ### The conjugated generator -/

/-- `sinh x / x`, extended by `1` at `0`. -/
def sinhc : ℝ → ℝ := Function.update (fun x => Real.sinh x / x) 0 1
theorem sinhc_zero : sinhc 0 = 1 := by simp [sinhc]
theorem mul_sinhc (x : ℝ) : x * sinhc x = Real.sinh x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [sinhc, Function.update_of_ne hx]; field_simp
theorem continuous_sinhc : Continuous sinhc := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx
    unfold sinhc
    rw [continuousAt_update_same]
    have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at h
    refine h.congr fun t => ?_
    ring
  · have : ContinuousAt (fun x => Real.sinh x / x) x := by fun_prop (disch := exact hx)
    unfold sinhc
    exact (continuousAt_update_of_ne hx).mpr this
def ga (ℓ : ℝ) (n : ℤ) : ℝ := Real.cosh (n * ℓ / 2)
def gb (ℓ : ℝ) (n : ℤ) : ℝ := n * sinhc (n * ℓ / 2)
def gc (ℓ : ℝ) (n : ℤ) : ℝ := ℓ / 2 * Real.sinh (n * ℓ / 2)
theorem gb_gc (ℓ : ℝ) (n : ℤ) : gb ℓ n * gc ℓ n = Real.sinh (n * ℓ / 2) ^ 2 := by
  have := mul_sinhc (n * ℓ / 2)
  unfold gb gc
  calc (n:ℝ) * sinhc (n * ℓ / 2) * (ℓ / 2 * Real.sinh (n * ℓ / 2))
      = (n * ℓ / 2 * sinhc (n * ℓ / 2)) * Real.sinh (n * ℓ / 2) := by ring
    _ = _ := by rw [this]; ring
def conjGen (ℓ : ℝ) (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![ga ℓ n, gb ℓ n; gc ℓ n, ga ℓ n], by
    rw [Matrix.det_fin_two_of, gb_gc]; unfold ga; nlinarith [Real.cosh_sq (n * ℓ / 2)]⟩
theorem coe_conjGen_smul (ℓ : ℝ) (n : ℤ) (w : ℍ) :
    ((conjGen ℓ n • w : ℍ) : ℂ) = (ga ℓ n * w + gb ℓ n) / (gc ℓ n * w + ga ℓ n) := by
  rw [coe_specialLinearGroup_apply]
  simp [conjGen]

theorem ga_le (ℓ : ℝ) (n : ℤ) : ga ℓ n ≤ 1 + |Real.sinh (n * ℓ / 2)| := by
  unfold ga
  have h := Real.cosh_sq (n * ℓ / 2)
  have hc := Real.cosh_pos (n * ℓ / 2)
  have : Real.sinh (n * ℓ / 2) ^ 2 = |Real.sinh (n * ℓ / 2)| ^ 2 := (sq_abs _).symm
  nlinarith [abs_nonneg (Real.sinh (n * ℓ / 2))]

theorem abs_sinh_ge (x : ℝ) : |x| ≤ |Real.sinh x| := by
  rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.mpr (abs_nonneg x)

theorem lattice_lower {ℓ R : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) {z w : ℂ}
    (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (n : ℤ) :
    |(n : ℝ)| / 2 - ‖z - w‖ ≤
      ‖((gc ℓ n : ℂ) * w + ga ℓ n) * z - ((ga ℓ n : ℂ) * w + gb ℓ n)‖ := by
  rcases hℓ.eq_or_lt with h0 | hpos
  · subst h0
    have e : ((gc 0 n : ℂ) * w + ga 0 n) * z - ((ga 0 n : ℂ) * w + gb 0 n) = (z - w) - n := by
      have hb0 : gb 0 n = n := by
        unfold gb; rw [show (n : ℝ) * 0 / 2 = 0 by ring, sinhc_zero, mul_one]
      rw [hb0]; simp [ga, gc]; ring
    rw [e]
    have h1 : ‖((n : ℤ) : ℂ)‖ = |(n : ℝ)| := by simp
    have h2 := norm_sub_norm_le ((n : ℤ) : ℂ) (z - w)
    have h3 : ‖z - w - n‖ = ‖((n : ℤ) : ℂ) - (z - w)‖ := norm_sub_rev _ _
    rw [h3]
    have := abs_nonneg (n : ℝ)
    have := norm_nonneg (z - w)
    linarith
  · set S := Real.sinh (n * ℓ / 2)
    set a := ga ℓ n
    have hb : gb ℓ n = 2 / ℓ * S := by
      have := mul_sinhc (n * ℓ / 2)
      unfold gb; field_simp; linarith
    have hc : gc ℓ n = ℓ / 2 * S := rfl
    have hR : 0 ≤ R := (norm_nonneg z).trans hz
    have e : ((gc ℓ n : ℂ) * w + a) * z - ((a : ℂ) * w + gb ℓ n) =
        (a : ℂ) * (z - w) - (S : ℂ) * ((2 / ℓ : ℝ) - (ℓ / 2 : ℝ) * w * z) := by
      rw [hb, hc]; push_cast; ring
    rw [e]
    have h1 : |S| * ‖((2 / ℓ : ℝ) : ℂ) - (ℓ / 2 : ℝ) * w * z‖ - a * ‖z - w‖ ≤
        ‖(a : ℂ) * (z - w) - (S : ℂ) * ((2 / ℓ : ℝ) - (ℓ / 2 : ℝ) * w * z)‖ := by
      have := norm_sub_norm_le ((S : ℂ) * ((2 / ℓ : ℝ) - (ℓ / 2 : ℝ) * w * z)) ((a : ℂ) * (z - w))
      rw [norm_sub_rev, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < a from Real.cosh_pos _)] at this
      exact this
    have h2 : 2 / ℓ - ℓ / 2 * R ^ 2 ≤ ‖((2 / ℓ : ℝ) : ℂ) - (ℓ / 2 : ℝ) * w * z‖ := by
      have := norm_sub_norm_le ((2 / ℓ : ℝ) : ℂ) ((ℓ / 2 : ℝ) * w * z)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
      have : ‖w‖ * ‖z‖ ≤ R ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
      nlinarith
    have h3 : a ≤ 1 + |S| := ga_le ℓ n
    have h4 : ‖z - w‖ ≤ 2 * R := (norm_sub_le z w).trans (by linarith)
    have h5 : |(n : ℝ)| * ℓ / 2 ≤ |S| := by
      have := abs_sinh_ge (n * ℓ / 2)
      rwa [abs_div, abs_mul, abs_of_pos hpos, abs_two] at this
    have h6 : 1 / ℓ ≤ 2 / ℓ - ℓ / 2 * R ^ 2 - 2 * R := by
      have hu : ℓ * (ℓ / 2 * R ^ 2 + 2 * R) ≤ 1 := by nlinarith [mul_nonneg hℓ hR]
      have : ℓ / 2 * R ^ 2 + 2 * R ≤ 1 / ℓ := by rw [le_div_iff₀ hpos]; linarith
      have : 2 / ℓ = 1 / ℓ + 1 / ℓ := by ring
      linarith
    have hS := abs_nonneg S
    have hzw := norm_nonneg (z - w)
    have h7 : |S| / ℓ - ‖z - w‖ ≤ |S| * (2 / ℓ - ℓ / 2 * R ^ 2) - a * ‖z - w‖ := by
      have : |S| / ℓ ≤ |S| * (2 / ℓ - ℓ / 2 * R ^ 2 - 2 * R) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h6 hS
      nlinarith
    have h8 : |(n : ℝ)| / 2 ≤ |S| / ℓ := by
      rw [le_div_iff₀ hpos]; linarith
    have h9 : |S| * (2 / ℓ - ℓ / 2 * R ^ 2) ≤ |S| * ‖((2 / ℓ : ℝ) : ℂ) - (ℓ / 2 : ℝ) * w * z‖ :=
      mul_le_mul_of_nonneg_left h2 hS
    linarith

/-! ### Distance formula -/

theorem denom_ne {a b c d : ℝ} {w p : ℍ} (hp : (p : ℂ) = (a * w + b) / (c * w + d)) :
    (c * (w : ℂ) + d) ≠ 0 := by
  intro h
  have := p.im_pos
  rw [← UpperHalfPlane.coe_im, hp, h, div_zero] at this
  simp at this

theorem cosh_dist_moebius {a b c d : ℝ} (hdet : a * d - b * c = 1) (z w p : ℍ)
    (hp : (p : ℂ) = (a * w + b) / (c * w + d)) :
    Real.cosh (dist z p) =
      1 + ‖(c * (w : ℂ) + d) * z - (a * w + b)‖ ^ 2 / (2 * z.im * w.im) := by
  have hD := denom_ne hp
  set D : ℂ := c * (w : ℂ) + d
  set N : ℂ := a * (w : ℂ) + b
  have him : p.im = w.im / Complex.normSq D := by
    rw [← UpperHalfPlane.coe_im, hp, Complex.div_im, ← sub_div]
    congr 1
    simp only [N, D, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, UpperHalfPlane.coe_re]
    linear_combination (w.im) * hdet
  have hdist : dist (z : ℂ) p = ‖D * z - N‖ / ‖D‖ := by
    rw [dist_eq_norm, hp, ← norm_div]
    congr 1
    field_simp
  rw [cosh_dist, hdist, him, Complex.normSq_eq_norm_sq]
  have hn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have := z.im_pos
  have := w.im_pos
  field_simp

/-! ### Distances for the conjugated family -/

theorem conjGen_det (ℓ : ℝ) (n : ℤ) : ga ℓ n * ga ℓ n - gb ℓ n * gc ℓ n = 1 := by
  rw [gb_gc]; unfold ga; nlinarith [Real.cosh_sq (n * ℓ / 2)]

/-- The lattice displacement `(cw+d)z - (aw+b)` for `γ_ℓ^n`. -/
def disp (ℓ : ℝ) (n : ℤ) (z w : ℂ) : ℂ :=
  ((gc ℓ n : ℂ) * w + ga ℓ n) * z - ((ga ℓ n : ℂ) * w + gb ℓ n)

theorem cosh_dist_conj (ℓ : ℝ) (n : ℤ) (z w : ℍ) :
    Real.cosh (dist z (conjGen ℓ n • w)) = 1 + ‖disp ℓ n z w‖ ^ 2 / (2 * z.im * w.im) :=
  cosh_dist_moebius (conjGen_det ℓ n) z w _ (coe_conjGen_smul ℓ n w)

theorem conjGen_zero_right_smul (ℓ : ℝ) (w : ℍ) : conjGen ℓ 0 • w = w := by
  apply UpperHalfPlane.ext; rw [coe_conjGen_smul]; simp [ga, gb, gc]

theorem gb_zero_left (n : ℤ) : gb 0 n = n := by
  unfold gb; rw [show (n : ℝ) * 0 / 2 = 0 by ring, sinhc_zero, mul_one]

/-- At `ℓ = 0` the family is the parabolic group: `γ_0^n w = w + n`. -/
theorem conjGen_zero_left_smul (n : ℤ) (w : ℍ) : conjGen 0 n • w = (n : ℝ) +ᵥ w := by
  apply UpperHalfPlane.ext
  rw [coe_conjGen_smul, coe_vadd, gb_zero_left]
  simp [ga, gc]; ring

theorem im_le_of_norm_le {z : ℍ} {R : ℝ} (hz : ‖(z : ℂ)‖ ≤ R) : z.im ≤ R :=
  ((le_abs_self _).trans (Complex.abs_im_le_norm (z : ℂ))).trans hz

theorem pos_of_norm_le {z : ℍ} {R : ℝ} (hz : ‖(z : ℂ)‖ ≤ R) : 0 < R :=
  z.im_pos.trans_le (im_le_of_norm_le hz)

/-- The uniform lattice weight `w_R(n) = 2R² / (2R² + max(|n|/2 - 2R, 0)²)`. -/
def latticeWeight (R : ℝ) (n : ℤ) : ℝ :=
  2 * R ^ 2 / (2 * R ^ 2 + (max (|(n : ℝ)| / 2 - 2 * R) 0) ^ 2)

theorem latticeWeight_nonneg (R : ℝ) (n : ℤ) : 0 ≤ latticeWeight R n := by
  unfold latticeWeight; positivity

/-- **Uniform lattice-point counting**: `1/cosh d(z, γ_ℓ^n w) ≤ w_R(n)` for all
`ℓ ∈ [0, 1/(4R)]`, `|z|, |w| ≤ R`. -/
theorem inv_cosh_le_latticeWeight {ℓ R : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (n : ℤ) :
    1 / Real.cosh (dist z (conjGen ℓ n • w)) ≤ latticeWeight R n := by
  rw [cosh_dist_conj]
  have hL := lattice_lower hℓ hℓR hz hw n
  have hzw : ‖(z : ℂ) - w‖ ≤ 2 * R := (norm_sub_le _ _).trans (by linarith)
  set X := ‖disp ℓ n z w‖
  have hX : |(n : ℝ)| / 2 - ‖(z : ℂ) - w‖ ≤ X := hL
  set m := max (|(n : ℝ)| / 2 - 2 * R) 0
  have hm0 : 0 ≤ m := le_max_right _ _
  have hmX : m ≤ X := max_le (by linarith) (norm_nonneg _)
  have hm2 : m ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hm0 hmX 2
  have hy := z.im_pos
  have hy' := w.im_pos
  have hs : 2 * z.im * w.im ≤ 2 * R ^ 2 := by
    nlinarith [im_le_of_norm_le hz, im_le_of_norm_le hw]
  have hR := pos_of_norm_le hz
  unfold latticeWeight
  rw [show 1 + X ^ 2 / (2 * z.im * w.im) = (2 * z.im * w.im + X ^ 2) / (2 * z.im * w.im) by
    field_simp, one_div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul hs hm2 (sq_nonneg m) (by positivity)
  nlinarith

theorem summable_latticeWeight {R : ℝ} (hR : 0 < R) : Summable (latticeWeight R) := by
  have hg : Summable (fun n : ℤ => 32 * R ^ 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  set N : ℤ := ⌈8 * R⌉
  have hfin : {n : ℤ | |(n : ℝ)| < 8 * R}.Finite := by
    refine (Set.finite_Icc (-N) N).subset fun n hn => ?_
    have hn' : |(n : ℝ)| < 8 * R := hn
    have h1 : (n : ℝ) < N := by
      have := Int.le_ceil (8 * R); linarith [le_abs_self (n : ℝ)]
    have h2 : (-N : ℝ) < n := by
      have := Int.le_ceil (8 * R); linarith [neg_abs_le (n : ℝ)]
    constructor
    · exact_mod_cast h2.le
    · exact_mod_cast h1.le
  refine Filter.eventually_cofinite.mpr (hfin.subset fun n hn => ?_)
  simp only [Set.mem_setOf_eq] at hn ⊢
  by_contra hge
  push_neg at hge
  apply hn
  rw [Real.norm_of_nonneg (latticeWeight_nonneg R n)]
  have hn2 : 0 < (n : ℝ) ^ 2 := by
    have : 0 < |(n : ℝ)| := by linarith
    rw [← sq_abs]; positivity
  have hm : |(n : ℝ)| / 4 ≤ max (|(n : ℝ)| / 2 - 2 * R) 0 := le_max_of_le_left (by linarith)
  have hm2 : (n : ℝ) ^ 2 / 16 ≤ (max (|(n : ℝ)| / 2 - 2 * R) 0) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hm 2
    rw [div_pow, sq_abs] at this; linarith
  unfold latticeWeight
  rw [div_le_iff₀ (by positivity)]
  rw [show 32 * R ^ 2 * (1 / (n : ℝ) ^ 2) * (2 * R ^ 2 + max (|(n : ℝ)| / 2 - 2 * R) 0 ^ 2) =
    2 * R ^ 2 * (16 * (2 * R ^ 2 + max (|(n : ℝ)| / 2 - 2 * R) 0 ^ 2) / (n : ℝ) ^ 2) by
      field_simp; ring]
  have : 1 ≤ 16 * (2 * R ^ 2 + max (|(n : ℝ)| / 2 - 2 * R) 0 ^ 2) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ hn2]; nlinarith
  nlinarith

/-! ### The periodized kernels -/

/-- One term `K_h(t, d(z, γ_ℓ^n w))`. -/
def conjTerm (ℓ t : ℝ) (z w : ℍ) (n : ℤ) : ℝ := heatKernel t (dist z (conjGen ℓ n • w))

/-- The `Γ_ℓ`-periodization in the conjugated (collar-to-cusp) coordinates. -/
def conjKernel (ℓ t : ℝ) (z w : ℍ) : ℝ := ∑' n : ℤ, conjTerm ℓ t z w n

/-- The parabolic periodization `K_0(t, z, w) = Σ_n K_h(t, d(z, w + n))` on `Γ₀ \ ℍ`. -/
def parKernel (t : ℝ) (z w : ℍ) : ℝ := ∑' n : ℤ, heatKernel t (dist z ((n : ℝ) +ᵥ w))

theorem conjKernel_zero (t : ℝ) (z w : ℍ) : conjKernel 0 t z w = parKernel t z w := by
  simp [conjKernel, conjTerm, conjGen_zero_left_smul, parKernel]

theorem conjTerm_zero (ℓ t : ℝ) (z w : ℍ) : conjTerm ℓ t z w 0 = heatKernel t (dist z w) := by
  simp [conjTerm, conjGen_zero_right_smul]

theorem conjTerm_nonneg {ℓ t : ℝ} (ht : 0 < t) (z w : ℍ) (n : ℤ) : 0 ≤ conjTerm ℓ t z w n :=
  heatKernel_nonneg ht _

theorem cosh_le_exp_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.cosh ρ ≤ Real.exp ρ := by
  rw [Real.cosh_eq]
  have : Real.exp (-ρ) ≤ Real.exp ρ := Real.exp_le_exp.mpr (by linarith)
  linarith

theorem exp_neg_dist_le_latticeWeight {ℓ R : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (n : ℤ) :
    Real.exp (-|dist z (conjGen ℓ n • w)|) ≤ latticeWeight R n := by
  rw [abs_of_nonneg dist_nonneg]
  exact (exp_neg_le_inv_cosh dist_nonneg).trans (inv_cosh_le_latticeWeight hℓ hℓR hz hw n)

/-- Termwise bound, uniform in `ℓ ∈ [0, 1/(4R)]`. -/
theorem conjTerm_le {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (n : ℤ) :
    conjTerm ℓ t z w n ≤ timeFactor t * latticeWeight R n :=
  (heatKernel_le_timeFactor ht _).trans (mul_le_mul_of_nonneg_left
    (exp_neg_dist_le_latticeWeight hℓ hℓR hz hw n) (timeFactor_pos ht).le)

theorem summable_conjTerm {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t)
    {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) : Summable (conjTerm ℓ t z w) :=
  Summable.of_nonneg_of_le (conjTerm_nonneg ht z w) (conjTerm_le hℓ hℓR ht hz hw)
    ((summable_latticeWeight (pos_of_norm_le hz)).mul_left _)

/-- **Convergence, uniformly in `ℓ ∈ [0, 1/(4R)]`.** -/
theorem conjKernel_le {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) :
    conjKernel ℓ t z w ≤ timeFactor t * ∑' n, latticeWeight R n := by
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum (conjTerm_le hℓ hℓR ht hz hw) (summable_conjTerm hℓ hℓR ht hz hw)
    ((summable_latticeWeight (pos_of_norm_le hz)).mul_left _)

theorem heatKernel_le_conjKernel {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t)
    {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) :
    heatKernel t (dist z w) ≤ conjKernel ℓ t z w := by
  rw [← conjTerm_zero ℓ t z w]
  exact (summable_conjTerm hℓ hℓR ht hz hw).le_tsum 0 fun n _ => conjTerm_nonneg ht z w n

/-- The parabolic periodization converges for every `t > 0`, `z`, `w`. -/
theorem summable_parTerm {t : ℝ} (ht : 0 < t) (z w : ℍ) :
    Summable (fun n : ℤ => heatKernel t (dist z ((n : ℝ) +ᵥ w))) := by
  have h := summable_conjTerm (ℓ := 0) (R := max ‖(z : ℂ)‖ ‖(w : ℂ)‖) le_rfl (by simp) ht
    (le_max_left _ _) (le_max_right _ _)
  have e : conjTerm 0 t z w = fun n : ℤ => heatKernel t (dist z ((n : ℝ) +ᵥ w)) :=
    funext fun n => by simp only [conjTerm, conjGen_zero_left_smul]
  rw [← e]; exact h

theorem parKernel_le {R t : ℝ} (ht : 0 < t) {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R)
    (hw : ‖(w : ℂ)‖ ≤ R) : parKernel t z w ≤ timeFactor t * ∑' n, latticeWeight R n := by
  rw [← conjKernel_zero]; exact conjKernel_le le_rfl (by simp) ht hz hw

/-! ### Near-diagonal small-time estimate, uniform in `ℓ` (paper p. 26, unnumbered; not (4.14)) -/

/-- The separation constant `δ_R = log(1 + 1/(32R²))`. -/
def sepConst (R : ℝ) : ℝ := Real.log (1 + 1 / (32 * R ^ 2))

theorem sepConst_nonneg (R : ℝ) : 0 ≤ sepConst R :=
  Real.log_nonneg (by have : 0 ≤ 1 / (32 * R ^ 2) := by positivity
                      linarith)

/-- Non-identity translates stay a definite distance away, uniformly in `ℓ`. -/
theorem sepConst_le_dist {ℓ R : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) {n : ℤ}
    (hn : n ≠ 0) : sepConst R ≤ dist z (conjGen ℓ n • w) := by
  have hL := lattice_lower hℓ hℓR hz hw n
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  set X := ‖disp ℓ n z w‖
  have hX : 1 / 4 ≤ X := by
    have : |(n : ℝ)| / 2 - ‖(z : ℂ) - w‖ ≤ X := hL
    linarith
  have hX2 : 1 / 16 ≤ X ^ 2 := by nlinarith
  have hy := z.im_pos
  have hy' := w.im_pos
  have hR := pos_of_norm_le hz
  have hs : 2 * z.im * w.im ≤ 2 * R ^ 2 := by
    nlinarith [im_le_of_norm_le hz, im_le_of_norm_le hw]
  have hcosh : 1 + 1 / (32 * R ^ 2) ≤ Real.cosh (dist z (conjGen ℓ n • w)) := by
    rw [cosh_dist_conj]
    have : 1 / (32 * R ^ 2) ≤ X ^ 2 / (2 * z.im * w.im) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  unfold sepConst
  calc Real.log (1 + 1 / (32 * R ^ 2)) ≤ Real.log (Real.cosh (dist z (conjGen ℓ n • w))) :=
        Real.log_le_log (by positivity) hcosh
    _ ≤ dist z (conjGen ℓ n • w) := by
        rw [Real.log_le_iff_le_exp (Real.cosh_pos _)]
        exact cosh_le_exp_of_nonneg dist_nonneg

/-- The off-diagonal factor `e^{-t/4} e^{2t} e^{-δ_R²/(8t)} / (4πt)`. -/
def offFactor (t R : ℝ) : ℝ :=
  Real.exp (-t / 4) * Real.exp (2 * t) * Real.exp (-sepConst R ^ 2 / (8 * t)) / (4 * π * t)

theorem offFactor_nonneg {t : ℝ} (ht : 0 < t) (R : ℝ) : 0 ≤ offFactor t R := by
  unfold offFactor; positivity

theorem conjTerm_le_off {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t) {z w : ℍ}
    (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) {n : ℤ}
    (hn : n ≠ 0) : conjTerm ℓ t z w n ≤ offFactor t R * latticeWeight R n := by
  have hsep := sepConst_le_dist hℓ hℓR hz hw hzw hn
  have h := heatKernel_le_split ht (sepConst_nonneg R)
    (hsep.trans (le_abs_self _))
  refine h.trans ?_
  have hw' := exp_neg_dist_le_latticeWeight hℓ hℓR hz hw n
  have hf := offFactor_nonneg ht R
  calc Real.exp (-t / 4) * Real.exp (2 * t) * Real.exp (-sepConst R ^ 2 / (8 * t)) *
        Real.exp (-|dist z (conjGen ℓ n • w)|) / (4 * π * t)
      = offFactor t R * Real.exp (-|dist z (conjGen ℓ n • w)|) := by unfold offFactor; ring
    _ ≤ offFactor t R * latticeWeight R n := mul_le_mul_of_nonneg_left hw' hf

/-- **Near-diagonal small-time estimate** (scalar model of the paper's unnumbered
`K_{hyp,A_ℓ} - K_{hyp,A_0} = O(e^{-a/t})` on p. 26; **not** (4.14), which is the off-diagonal
bound as `d_hyp(x,y) → ∞`): for `|z|, |w| ≤ R` (**both** points bounded, whereas the paper
needs only one point away from the developing cusp) and `|z - w| ≤ 1/4` (Euclidean),
uniformly in `ℓ ∈ [0, 1/(4R)]`,
`0 ≤ K_ℓ(t,z,w) - K_h(t, d(z,w)) ≤ e^{-t/4} e^{2t} e^{-δ_R²/(8t)}/(4πt) · Σ_n w_R(n)`.
Applying it at `ℓ` and at `0` and subtracting gives the paper's `O(e^{-a/t})` comparison. -/
theorem conjKernel_sub_le {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t)
    {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) :
    0 ≤ conjKernel ℓ t z w - heatKernel t (dist z w) ∧
      conjKernel ℓ t z w - heatKernel t (dist z w) ≤
        offFactor t R * ∑' n, latticeWeight R n := by
  refine ⟨sub_nonneg.mpr (heatKernel_le_conjKernel hℓ hℓR ht hz hw), ?_⟩
  have hS := summable_conjTerm hℓ hℓR ht hz hw
  have hW := (summable_latticeWeight (pos_of_norm_le hz)).mul_left (offFactor t R)
  rw [conjKernel, hS.tsum_eq_add_tsum_ite 0, conjTerm_zero, add_sub_cancel_left,
    ← tsum_mul_left]
  have hle : ∀ n : ℤ, (if n = 0 then 0 else conjTerm ℓ t z w n) ≤
      offFactor t R * latticeWeight R n := by
    intro n
    split_ifs with hn
    · exact mul_nonneg (offFactor_nonneg ht R) (latticeWeight_nonneg R n)
    · exact conjTerm_le_off hℓ hℓR ht hz hw hzw hn
  have hnn : ∀ n : ℤ, 0 ≤ (if n = 0 then 0 else conjTerm ℓ t z w n) := by
    intro n; split_ifs
    · exact le_rfl
    · exact conjTerm_nonneg ht z w n
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le hnn hle hW) hW

/-- **Near-diagonal small-time estimate, Gaussian form** (from `conjKernel_sub_le`; not the
paper's (4.14)): uniformly in `ℓ ∈ [0, 1/(4R)]`, for `|z|, |w| ≤ R` and `|z - w| ≤ 1/4`,
`K_ℓ(t,z,w) ≤ e^{-t/4} e^{-d(z,w)²/(4t)}/(4πt) + e^{-t/4} e^{2t} e^{-δ_R²/(8t)}/(4πt) · Σ w_R`. -/
theorem conjKernel_le_gaussian {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t)
    {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) :
    conjKernel ℓ t z w ≤
      Real.exp (-t / 4) * Real.exp (-dist z w ^ 2 / (4 * t)) / (4 * π * t) +
        offFactor t R * ∑' n, latticeWeight R n := by
  have h1 := (conjKernel_sub_le hℓ hℓR ht hz hw hzw).2
  have h2 := heatKernel_le ht (dist z w)
  linarith

end ArithCoh.Jorgenson.ModelHeat
