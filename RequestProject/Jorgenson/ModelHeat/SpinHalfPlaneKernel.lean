module

public import RequestProject.Jorgenson.ModelHeat.CollarLimit

/-!
# Weight-one (spinor) point-pair kernels on `ℍ`: the interface for `K_{hyp,h,S}` (4.2)

Sections of `S = K^{1/2}` on `ℍ` are written in the unitary frame `(Im z)^{-1/2} (dz)^{1/2}`. The
lift of `g ∈ SL(2, ℝ)` acts on that frame through the unimodular automorphy factor
`spinFactor g z = j(g,z)/|j(g,z)|`, `j(g,z) = cz + d` (`jac`), a genuine cocycle on `SL(2, ℝ)`
(`spinFactor_mul`). Choosing the lift `±g` of a deck transformation is choosing the spin
structure; with the positive lifts used below, the NS (twisted) structure carries the extra
phase `(-1)^n` (see `SpinCollarLimit.lean`).

* `spinPhase z w = i (z̄ - w)/|z - w̄|` is the unimodular weight-one two-point function:
  `spinPhase z z = 1` and **`spinPhase_smul`**:
  `spinPhase (g z) (g w) = spinFactor g z · spinPhase z w · conj (spinFactor g w)`.
  Every `SL(2,ℝ)`-equivariant weight-one kernel is `f(d(z,w)) · spinPhase z w`.
* `SpinProfile`: the **interface for the h-kernel**. It is a radial profile `f t ρ`, jointly
  continuous for `t > 0`, dominated by the scalar McKean kernel:
  `‖f t ρ‖ ≤ e^{ct} K_h(t, ρ)`. For the actual spinor heat kernel this domination is Kato's
  (diamagnetic) inequality for the Bochner Laplacian `∇*∇`, together with the constant
  Weitzenböck shift `Δ_S = ∇*∇ + const`. The paper's d-Laplacian has the same principal part as
  `y²Δ`, so the time normalization matches `McKean.heatKernel`.
  **Not constructed here:** the weight-one heat kernel on `ℍ` itself (Fay/Oshima integral
  formula), its heat equation, and Kato's inequality. `mcKeanSpinProfile` (the scalar profile with the
  spin phase) shows that the interface is consistent and non-degenerate; it is *not* the spinor heat
  kernel.
* `spinKernel F t z w = F.f t (d(z,w)) · spinPhase z w`, with **`spinKernel_smul`** (equivariance),
  `norm_spinKernel_le` (domination) and `norm_spinKernel_le_gaussian` (the explicit Gaussian
  hypothesis of Codex's `Cylinder.spinPeriodization_summable`, with `a = 1/(4t)`).
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane ComplexConjugate

namespace ArithCoh.Jorgenson.ModelHeat

/-! ### The automorphy factor of `SL(2, ℝ)` -/

/-- `j(g, z) = cz + d`. -/
def jac (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) : ℂ := (g 1 0 : ℂ) * z + (g 1 1 : ℂ)

theorem coe_sl_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / jac g z := by
  rw [coe_specialLinearGroup_apply]; rfl

theorem sl_det (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

theorem jac_ne_zero (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) : jac g z ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [jac, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    UpperHalfPlane.coe_im, UpperHalfPlane.coe_re, zero_mul, add_zero, Complex.zero_im,
    Complex.add_re, Complex.mul_re, sub_zero, Complex.zero_re] at him hre
  have hc : g 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact h
    · exact absurd h z.im_pos.ne'
  rw [hc, zero_mul, zero_add] at hre
  have := sl_det g
  rw [hc, hre] at this
  simp at this

theorem norm_jac_pos (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) : 0 < ‖jac g z‖ :=
  norm_pos_iff.mpr (jac_ne_zero g z)

/-- The cocycle relation `j(gh, z) = j(g, hz) j(h, z)`. -/
theorem jac_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    jac (g * h) z = jac g (h • z) * jac h z := by
  have hj := jac_ne_zero h z
  have e1 : jac (g * h) z = (g 1 0 : ℂ) * ((h 0 0 : ℂ) * z + (h 0 1 : ℂ)) +
      (g 1 1 : ℂ) * jac h z := by
    simp only [jac, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    push_cast; ring
  rw [e1, show jac g (h • z) = (g 1 0 : ℂ) * ((h • z : ℍ) : ℂ) + (g 1 1 : ℂ) from rfl,
    coe_sl_smul, add_mul, mul_assoc, div_mul_cancel₀ _ hj]

/-- The unimodular factor `j/|j|` through which `g` acts on the unitary spinor frame. -/
def spinFactor (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) : ℂ := jac g z / (‖jac g z‖ : ℂ)

theorem norm_spinFactor (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    ‖spinFactor g z‖ = 1 := by
  rw [spinFactor, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_jac_pos g z).ne']

theorem spinFactor_mul_conj (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    spinFactor g z * conj (spinFactor g z) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_spinFactor]; simp

theorem conj_spinFactor_mul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    conj (spinFactor g z) * spinFactor g z = 1 := by
  rw [mul_comm, spinFactor_mul_conj]

/-- Phases of a product with a positive real factor. -/
theorem phase_mul_of_pos {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {e : ℝ} (he : 0 < e)
    (h : a * b = (e : ℂ) * c) :
    a / (‖a‖ : ℂ) * (b / (‖b‖ : ℂ)) = c / (‖c‖ : ℂ) := by
  have hc : c ≠ 0 := by
    intro hc; rw [hc, mul_zero] at h; exact mul_ne_zero ha hb h
  have hn : ‖c‖ = ‖a‖ * ‖b‖ / e := by
    have := congrArg norm h
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg he.le] at this
    field_simp; linarith
  have ha' : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr ha).ne'
  have hb' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hb).ne'
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  rw [hn]
  push_cast
  field_simp
  linear_combination h

/-- **Cocycle for the unimodular factor.** -/
theorem spinFactor_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z : ℍ) :
    spinFactor (g * h) z = spinFactor g (h • z) * spinFactor h z := by
  symm
  exact phase_mul_of_pos (jac_ne_zero g _) (jac_ne_zero h z) one_pos
    (by rw [jac_mul, Complex.ofReal_one, one_mul])

/-! ### The weight-one two-point phase -/

/-- `spinPhase z w = i (z̄ - w)/|z - w̄|`. -/
def spinPhase (z w : ℍ) : ℂ :=
  Complex.I * (conj (z : ℂ) - w) / (‖(z : ℂ) - conj (w : ℂ)‖ : ℂ)

theorem sub_conj_ne_zero (z w : ℍ) : (z : ℂ) - conj (w : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, UpperHalfPlane.coe_im, sub_neg_eq_add,
    Complex.zero_im] at this
  linarith [z.im_pos, w.im_pos]

theorem norm_conj_sub (z w : ℍ) : ‖conj (z : ℂ) - w‖ = ‖(z : ℂ) - conj (w : ℂ)‖ := by
  rw [← Complex.norm_conj, map_sub, Complex.conj_conj]

theorem norm_spinPhase (z w : ℍ) : ‖spinPhase z w‖ = 1 := by
  have hn := norm_pos_iff.mpr (sub_conj_ne_zero z w)
  rw [spinPhase, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), norm_conj_sub, div_self hn.ne']

theorem spinPhase_self (z : ℍ) : spinPhase z z = 1 := by
  have hz := z.im_pos
  have e1 : conj (z : ℂ) - z = -(2 * z.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have e2 : (z : ℂ) - conj (z : ℂ) = (2 * z.im : ℝ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  have hn : ‖(z : ℂ) - conj (z : ℂ)‖ = 2 * z.im := by
    rw [e2, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [spinPhase, e1, hn]
  have : ((2 * z.im : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * z.im) ≠ 0)
  field_simp
  rw [Complex.I_sq]; ring

/-- The basic Möbius identity `conj(gz) - gw = (z̄ - w)/(conj(j(g,z)) j(g,w))`. -/
theorem conj_smul_sub_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z w : ℍ) :
    conj ((g • z : ℍ) : ℂ) - (g • w : ℍ) =
      (conj (z : ℂ) - w) / (conj (jac g z) * jac g w) := by
  have hz := jac_ne_zero g z
  have hw := jac_ne_zero g w
  have ec : conj (jac g z) = (g 1 0 : ℂ) * conj (z : ℂ) + (g 1 1 : ℂ) := by
    simp only [jac, map_add, map_mul, Complex.conj_ofReal]
  have hz' : (g 1 0 : ℂ) * conj (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    rw [← ec]; exact (map_ne_zero _).mpr hz
  have e1 : conj ((g • z : ℍ) : ℂ) =
      ((g 0 0 : ℂ) * conj (z : ℂ) + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * conj (z : ℂ) + (g 1 1 : ℂ)) := by
    rw [coe_sl_smul, map_div₀, ← ec]
    simp only [map_add, map_mul, Complex.conj_ofReal]
  have hdet : (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
    exact_mod_cast sl_det g
  rw [e1, coe_sl_smul, ec]
  rw [jac] at hw ⊢
  have hz'' : conj (z : ℂ) * (g 1 0 : ℂ) + (g 1 1 : ℂ) ≠ 0 := by rwa [mul_comm]
  field_simp
  linear_combination (conj (z : ℂ) - (w : ℂ)) * hdet

/-- **Weight-one equivariance of the phase.** -/
theorem spinPhase_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (z w : ℍ) :
    spinPhase (g • z) (g • w) = spinFactor g z * spinPhase z w * conj (spinFactor g w) := by
  have hz := jac_ne_zero g z
  have hw := jac_ne_zero g w
  have hN := sub_conj_ne_zero z w
  have hN' : conj (z : ℂ) - w ≠ 0 := by
    intro h; apply hN; have := congrArg conj h; simpa [map_sub] using this
  have hnorm : ‖((g • z : ℍ) : ℂ) - conj ((g • w : ℍ) : ℂ)‖ =
      ‖(z : ℂ) - conj (w : ℂ)‖ / (‖jac g z‖ * ‖jac g w‖) := by
    rw [← norm_conj_sub, conj_smul_sub_smul, norm_div, norm_mul, Complex.norm_conj, norm_conj_sub]
  unfold spinPhase spinFactor
  rw [conj_smul_sub_smul, hnorm, map_div₀, Complex.conj_ofReal]
  have hzn : (‖jac g z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_jac_pos g z).ne'
  have hwn : (‖jac g w‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_jac_pos g w).ne'
  have hNn : (‖(z : ℂ) - conj (w : ℂ)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hN).ne'
  have hcz : conj (jac g z) ≠ 0 := (map_ne_zero _).mpr hz
  have h1 : (‖jac g z‖ : ℂ) ^ 2 = jac g z * conj (jac g z) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have h2 : (‖jac g w‖ : ℂ) ^ 2 = jac g w * conj (jac g w) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  push_cast
  field_simp
  linear_combination (‖jac g w‖ : ℂ) ^ 2 * h1 + jac g z * conj (jac g z) * h2

theorem continuous_spinPhase : Continuous (fun p : ℍ × ℍ => spinPhase p.1 p.2) := by
  have hz : Continuous (fun p : ℍ × ℍ => ((p.1 : ℍ) : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp continuous_fst
  have hw : Continuous (fun p : ℍ × ℍ => ((p.2 : ℍ) : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp continuous_snd
  have hN : Continuous (fun p : ℍ × ℍ => (‖((p.1 : ℍ) : ℂ) - conj ((p.2 : ℍ) : ℂ)‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (hz.sub (Complex.continuous_conj.comp hw)).norm
  refine (continuous_const.mul ((Complex.continuous_conj.comp hz).sub hw)).div hN fun p => ?_
  exact_mod_cast (norm_pos_iff.mpr (sub_conj_ne_zero p.1 p.2)).ne'

/-! ### The interface for the spinor h-kernel -/

/-- A radial profile for a weight-one (spinor) heat kernel on `ℍ`: jointly continuous for
`t > 0` and dominated by `e^{ct}` times the scalar McKean kernel. -/
structure SpinProfile where
  /-- the radial profile `f(t, ρ)` -/
  f : ℝ → ℝ → ℂ
  /-- the domination exponent -/
  c : ℝ
  cont : ∀ p : ℝ × ℝ, 0 < p.1 → ContinuousAt (fun q : ℝ × ℝ => f q.1 q.2) p
  dom : ∀ t ρ, 0 < t → ‖f t ρ‖ ≤ Real.exp (c * t) * heatKernel t ρ

/-- The kernel `K(t, z, w) = f(t, d(z,w)) · spinPhase z w`. -/
def spinKernel (F : SpinProfile) (t : ℝ) (z w : ℍ) : ℂ := F.f t (dist z w) * spinPhase z w

theorem norm_spinKernel (F : SpinProfile) (t : ℝ) (z w : ℍ) :
    ‖spinKernel F t z w‖ = ‖F.f t (dist z w)‖ := by
  rw [spinKernel, norm_mul, norm_spinPhase, mul_one]

theorem norm_spinKernel_le (F : SpinProfile) {t : ℝ} (ht : 0 < t) (z w : ℍ) :
    ‖spinKernel F t z w‖ ≤ Real.exp (F.c * t) * heatKernel t (dist z w) := by
  rw [norm_spinKernel]; exact F.dom t _ ht

/-- **Equivariance**: `K(t, gz, gw) = spinFactor g z · K(t, z, w) · conj (spinFactor g w)`. -/
theorem spinKernel_smul (F : SpinProfile) (t : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ)
    (z w : ℍ) :
    spinKernel F t (g • z) (g • w) = spinFactor g z * spinKernel F t z w * conj (spinFactor g w) := by
  rw [spinKernel, spinKernel, dist_smul, spinPhase_smul]; ring

/-- The Gaussian hypothesis of Codex's `Cylinder.spinPeriodization_summable`, with `a = 1/(4t)`. -/
theorem norm_spinKernel_le_gaussian (F : SpinProfile) {t : ℝ} (ht : 0 < t) (z w : ℍ) :
    ‖spinKernel F t z w‖ ≤ Real.exp (F.c * t) * Real.exp (-t / 4) / (4 * π * t) *
      Real.exp (-(1 / (4 * t)) * dist z w ^ 2) := by
  refine (norm_spinKernel_le F ht z w).trans ?_
  have h := heatKernel_le ht (dist z w)
  have e : Real.exp (-(1 / (4 * t)) * dist z w ^ 2) = Real.exp (-dist z w ^ 2 / (4 * t)) := by
    congr 1; ring
  rw [e]
  calc Real.exp (F.c * t) * heatKernel t (dist z w)
      ≤ Real.exp (F.c * t) * (Real.exp (-t / 4) * Real.exp (-dist z w ^ 2 / (4 * t)) /
          (4 * π * t)) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

theorem continuousAt_spinKernel (F : SpinProfile) {α : Type*} [TopologicalSpace α]
    {τ : α → ℝ} {Z W : α → ℍ} (hτ : Continuous τ) (hZ : Continuous Z) (hW : Continuous W)
    {a : α} (ha : 0 < τ a) :
    ContinuousAt (fun x => spinKernel F (τ x) (Z x) (W x)) a := by
  unfold spinKernel
  have hg : Continuous (fun x => (τ x, dist (Z x) (W x))) := hτ.prodMk (hZ.dist hW)
  have hf := (F.cont (τ a, dist (Z a) (W a)) ha).comp (f := fun x => (τ x, dist (Z x) (W x)))
    hg.continuousAt
  exact hf.mul ((continuous_spinPhase.comp (hZ.prodMk hW)).continuousAt)

/-- The scalar McKean profile with the spin phase: a non-degenerate inhabitant of the
interface. It is **not** the spinor heat kernel. -/
def mcKeanSpinProfile : SpinProfile where
  f t ρ := (heatKernel t ρ : ℂ)
  c := 0
  cont p hp := Complex.continuous_ofReal.continuousAt.comp (continuousAt_heatKernel hp)
  dom t ρ ht := by
    rw [Complex.norm_real, Real.norm_of_nonneg (heatKernel_nonneg ht ρ), zero_mul, Real.exp_zero,
      one_mul]

theorem spinKernel_mcKean_self {t : ℝ} (ht : 0 < t) (z : ℍ) :
    spinKernel mcKeanSpinProfile t z z = (heatKernel t 0 : ℂ) ∧ 0 < heatKernel t 0 := by
  refine ⟨?_, heatKernel_pos ht 0⟩
  simp [spinKernel, mcKeanSpinProfile, spinPhase_self]

end ArithCoh.Jorgenson.ModelHeat
