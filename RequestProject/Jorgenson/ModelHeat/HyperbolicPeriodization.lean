module

public import RequestProject.Jorgenson.ModelHeat.McKean

/-!
# Periodization of the model heat kernel over the hyperbolic group `Γ_ℓ`

`Γ_ℓ = ⟨z ↦ e^ℓ z⟩` acts on the actual upper half-plane `ℍ` (Mathlib) through the action of
positive reals; `dil ℓ n w = e^{nℓ} w`. This is the deck group of the Fermi-coordinate
cylinder of `Degeneration/HyperbolicCylinder.lean` (`Cylinder.deck`). The periodized kernel

  `K_ℓ(t, z, w) = Σ_{n ∈ ℤ} K_h(t, d(z, e^{nℓ} w))`

(`hypKernel`), with `d` Mathlib's hyperbolic distance on `ℍ`, converges absolutely, with the
explicit bound (`hypKernel_le`)

  `K_ℓ(t, z, w) ≤ (e^{3t/4}/(4πt)) · e^{|log Im z - log Im w|} · (1 + e^{-ℓ})/(1 - e^{-ℓ})`,

whose `ℓ`-dependence `coth(ℓ/2) ~ 2/ℓ` is the expected order. Lattice-point counting is the
elementary inequality `d(z, e^{nℓ} w) ≥ |log Im z - log Im w - nℓ|` (`dist_dil_ge`, from
Mathlib's `dist_log_im_le`).

Also proved: uniform convergence of partial sums on the sets `hypBox B t₀ t₁`
(`tendstoUniformlyOn_hypKernel`), joint continuity on `t > 0` (`continuousAt_hypKernel`),
positivity, symmetry, and `Γ_ℓ`-invariance in each variable (so `K_ℓ` descends to
`Γ_ℓ \ ℍ`).
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

/-! ### From the Gaussian to exponential decay -/

/-- The time factor `e^{-t/4} e^{t} / (4πt)` in `K_h(t, ρ) ≤ timeFactor t · e^{-|ρ|}`. -/
def timeFactor (t : ℝ) : ℝ := Real.exp (-t / 4) * Real.exp t / (4 * π * t)

theorem timeFactor_pos {t : ℝ} (ht : 0 < t) : 0 < timeFactor t := by
  unfold timeFactor; positivity

theorem timeFactor_le {t t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Icc t₀ t₁) :
    timeFactor t ≤ Real.exp t₁ / (4 * π * t₀) := by
  unfold timeFactor
  have h1 : Real.exp (-t / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have h2 : Real.exp t ≤ Real.exp t₁ := Real.exp_le_exp.mpr ht.2
  have h3 : 0 < 4 * π * t₀ := by positivity
  have h4 : 4 * π * t₀ ≤ 4 * π * t := by have := ht.1; gcongr
  have h5 : 0 < 4 * π * t := by linarith
  calc Real.exp (-t / 4) * Real.exp t / (4 * π * t)
      ≤ 1 * Real.exp t₁ / (4 * π * t) := by
        gcongr
    _ ≤ Real.exp t₁ / (4 * π * t₀) := by
        rw [one_mul]; exact div_le_div_of_nonneg_left (Real.exp_pos _).le h3 h4

theorem heatKernel_nonneg {t : ℝ} (ht : 0 < t) (ρ : ℝ) : 0 ≤ heatKernel t ρ :=
  (heatKernel_pos ht ρ).le

theorem heatKernel_le_timeFactor {t : ℝ} (ht : 0 < t) (ρ : ℝ) :
    heatKernel t ρ ≤ timeFactor t * Real.exp (-|ρ|) := by
  have h := heatKernel_le_exp_neg ht ρ 1
  simp only [one_pow, one_mul, neg_mul] at h
  calc heatKernel t ρ ≤ _ := h
    _ = timeFactor t * Real.exp (-|ρ|) := by unfold timeFactor; ring

theorem exp_neg_le_inv_cosh {ρ : ℝ} (hρ : 0 ≤ ρ) : Real.exp (-ρ) ≤ 1 / Real.cosh ρ := by
  have hc : Real.cosh ρ ≤ Real.exp ρ := by
    rw [Real.cosh_eq]
    have : Real.exp (-ρ) ≤ Real.exp ρ := Real.exp_le_exp.mpr (by linarith)
    linarith
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.cosh_pos ρ) hc

/-! ### The hyperbolic group `Γ_ℓ` -/

/-- The element `z ↦ e^{nℓ} z` of `Γ_ℓ`. -/
def dil (ℓ : ℝ) (n : ℤ) (w : ℍ) : ℍ :=
  (⟨Real.exp (n * ℓ), Real.exp_pos _⟩ : {x : ℝ // 0 < x}) • w

theorem coe_dil (ℓ : ℝ) (n : ℤ) (w : ℍ) :
    (dil ℓ n w : ℂ) = (Real.exp (n * ℓ) : ℂ) * (w : ℂ) := by
  simp [dil, coe_pos_real_smul, Complex.real_smul]

theorem dil_im (ℓ : ℝ) (n : ℤ) (w : ℍ) : (dil ℓ n w).im = Real.exp (n * ℓ) * w.im :=
  pos_real_im _ _

theorem dil_zero (ℓ : ℝ) (w : ℍ) : dil ℓ 0 w = w := by
  apply UpperHalfPlane.ext; simp [coe_dil]

theorem dil_dil (ℓ : ℝ) (n m : ℤ) (w : ℍ) : dil ℓ n (dil ℓ m w) = dil ℓ (n + m) w := by
  apply UpperHalfPlane.ext
  simp only [coe_dil, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  push_cast; ring_nf

theorem isometry_dil (ℓ : ℝ) (n : ℤ) : Isometry (dil ℓ n) :=
  isometry_pos_mul _

theorem continuous_dil (ℓ : ℝ) (n : ℤ) : Continuous (dil ℓ n) :=
  (isometry_dil ℓ n).continuous

/-- Lattice-point counting for `Γ_ℓ`: `d(z, e^{nℓ} w) ≥ |log Im z - log Im w - nℓ|`. -/
theorem dist_dil_ge (ℓ : ℝ) (n : ℤ) (z w : ℍ) :
    |Real.log z.im - Real.log w.im - n * ℓ| ≤ dist z (dil ℓ n w) := by
  have h := dist_log_im_le z (dil ℓ n w)
  rw [Real.dist_eq, dil_im, Real.log_mul (Real.exp_pos _).ne' w.im_pos.ne', Real.log_exp] at h
  convert h using 2; ring

/-- One term of the periodization. -/
def hypTerm (ℓ t : ℝ) (z w : ℍ) (n : ℤ) : ℝ := heatKernel t (dist z (dil ℓ n w))

/-- The periodized kernel `K_ℓ(t, z, w) = Σ_n K_h(t, d(z, e^{nℓ} w))` on `Γ_ℓ \ ℍ`. -/
def hypKernel (ℓ t : ℝ) (z w : ℍ) : ℝ := ∑' n : ℤ, hypTerm ℓ t z w n

theorem hasSum_geom_int {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℤ => r ^ n.natAbs) ((1 + r) / (1 - r)) := by
  have h1 : HasSum (fun n : ℕ => r ^ ((n : ℤ).natAbs)) (1 - r)⁻¹ := by
    simpa using hasSum_geometric_of_lt_one hr0 hr1
  have e : ∀ n : ℕ, r ^ ((-((n : ℤ) + 1)).natAbs) = r * r ^ n := by
    intro n
    rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega, pow_succ']
  have h2 : HasSum (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) (r * (1 - r)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    exact (funext e : (fun n : ℕ => r ^ ((-((n : ℤ) + 1)).natAbs)) = fun n => r * r ^ n) ▸ h
  have h3 : HasSum (fun n : ℤ => r ^ n.natAbs) ((1 - r)⁻¹ + r * (1 - r)⁻¹) :=
    HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => r ^ n.natAbs) h1 h2
  have hne : 1 - r ≠ 0 := by linarith
  rw [show (1 + r) / (1 - r) = (1 - r)⁻¹ + r * (1 - r)⁻¹ by field_simp]
  exact h3

theorem natAbs_cast_eq_abs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

theorem exp_neg_abs_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ) (n : ℤ) :
    Real.exp (-|a - n * ℓ|) ≤ Real.exp |a| * Real.exp (-ℓ) ^ n.natAbs := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp, natAbs_cast_eq_abs]
  have h1 : |(n : ℝ) * ℓ| = |(n : ℝ)| * ℓ := by rw [abs_mul, abs_of_pos hℓ]
  have h2 : |(n : ℝ) * ℓ| ≤ |a| + |a - n * ℓ| := by
    calc |(n : ℝ) * ℓ| = |a - (a - n * ℓ)| := by ring_nf
      _ ≤ |a| + |a - n * ℓ| := abs_sub _ _
  nlinarith

/-- Termwise bound with explicit `ℓ`-dependence. -/
theorem hypTerm_le {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) (n : ℤ) :
    hypTerm ℓ t z w n ≤ timeFactor t * Real.exp |Real.log z.im - Real.log w.im| *
      Real.exp (-ℓ) ^ n.natAbs := by
  unfold hypTerm
  refine (heatKernel_le_timeFactor ht _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (timeFactor_pos ht).le
  refine le_trans ?_ (exp_neg_abs_sub_le hℓ _ n)
  rw [Real.exp_le_exp, neg_le_neg_iff, abs_of_nonneg dist_nonneg]
  exact dist_dil_ge ℓ n z w

theorem hypTerm_nonneg {ℓ t : ℝ} (ht : 0 < t) (z w : ℍ) (n : ℤ) : 0 ≤ hypTerm ℓ t z w n :=
  heatKernel_nonneg ht _

theorem summable_hypTerm {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    Summable (hypTerm ℓ t z w) :=
  Summable.of_nonneg_of_le (hypTerm_nonneg ht z w) (hypTerm_le hℓ ht z w)
    ((hasSum_geom_int (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).summable.mul_left _)

/-- **Convergence with explicit `ℓ`-dependence**:
`K_ℓ(t,z,w) ≤ e^{3t/4}/(4πt) · e^{|log Im z - log Im w|} · (1 + e^{-ℓ})/(1 - e^{-ℓ})`. -/
theorem hypKernel_le {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    hypKernel ℓ t z w ≤ timeFactor t * Real.exp |Real.log z.im - Real.log w.im| *
      ((1 + Real.exp (-ℓ)) / (1 - Real.exp (-ℓ))) := by
  have hg := (hasSum_geom_int (Real.exp_pos (-ℓ)).le
    (Real.exp_lt_one_iff.mpr (by linarith))).mul_left
    (timeFactor t * Real.exp |Real.log z.im - Real.log w.im|)
  rw [← hg.tsum_eq]
  exact Summable.tsum_le_tsum (hypTerm_le hℓ ht z w) (summable_hypTerm hℓ ht z w) hg.summable

theorem hypTerm_zero (ℓ t : ℝ) (z w : ℍ) : hypTerm ℓ t z w 0 = heatKernel t (dist z w) := by
  simp [hypTerm, dil_zero]

/-- The identity term is a lower bound; in particular `K_ℓ > 0`. -/
theorem heatKernel_le_hypKernel {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    heatKernel t (dist z w) ≤ hypKernel ℓ t z w := by
  rw [← hypTerm_zero ℓ t z w]
  exact (summable_hypTerm hℓ ht z w).le_tsum 0 fun n _ => hypTerm_nonneg ht z w n

theorem hypKernel_pos {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    0 < hypKernel ℓ t z w :=
  (heatKernel_pos ht _).trans_le (heatKernel_le_hypKernel hℓ ht z w)

/-- `Γ_ℓ`-invariance in the second variable. -/
theorem hypKernel_dil_right (ℓ t : ℝ) (z w : ℍ) (m : ℤ) :
    hypKernel ℓ t z (dil ℓ m w) = hypKernel ℓ t z w := by
  unfold hypKernel hypTerm
  simp only [dil_dil]
  exact (Equiv.addRight m).tsum_eq (fun n => heatKernel t (dist z (dil ℓ n w)))

/-- Diagonal `Γ_ℓ`-invariance. -/
theorem hypKernel_dil_dil (ℓ t : ℝ) (z w : ℍ) (m : ℤ) :
    hypKernel ℓ t (dil ℓ m z) (dil ℓ m w) = hypKernel ℓ t z w := by
  unfold hypKernel hypTerm
  congr 1; funext n
  rw [dil_dil, add_comm, ← dil_dil, (isometry_dil ℓ m).dist_eq]

/-- `Γ_ℓ`-invariance in the first variable. -/
theorem hypKernel_dil_left (ℓ t : ℝ) (z w : ℍ) (m : ℤ) :
    hypKernel ℓ t (dil ℓ m z) w = hypKernel ℓ t z w := by
  conv_lhs => rw [show w = dil ℓ m (dil ℓ (-m) w) by rw [dil_dil, add_neg_cancel, dil_zero]]
  rw [hypKernel_dil_dil, hypKernel_dil_right]

/-- Symmetry. -/
theorem hypKernel_symm (ℓ t : ℝ) (z w : ℍ) : hypKernel ℓ t z w = hypKernel ℓ t w z := by
  unfold hypKernel hypTerm
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1; funext n
  simp only [Equiv.neg_apply]
  have : dist z (dil ℓ (-n) w) = dist (dil ℓ n z) w := by
    rw [← (isometry_dil ℓ n).dist_eq z, dil_dil, add_neg_cancel, dil_zero]
  rw [this, dist_comm]

/-! ### Uniform convergence and continuity -/

/-- Parameter sets on which the periodization converges uniformly. Every compact subset of
`(0, ∞) × ℍ × ℍ` lies in one of them. -/
def hypBox (B t₀ t₁ : ℝ) : Set (ℝ × ℍ × ℍ) :=
  {p | p.1 ∈ Icc t₀ t₁ ∧ |Real.log p.2.1.im - Real.log p.2.2.im| ≤ B}

theorem hypTerm_le_box {ℓ B t₀ t₁ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 < t₀) {p : ℝ × ℍ × ℍ}
    (hp : p ∈ hypBox B t₀ t₁) (n : ℤ) :
    hypTerm ℓ p.1 p.2.1 p.2.2 n ≤
      Real.exp t₁ / (4 * π * t₀) * Real.exp B * Real.exp (-ℓ) ^ n.natAbs := by
  have ht : 0 < p.1 := ht₀.trans_le hp.1.1
  refine (hypTerm_le hℓ ht _ _ n).trans ?_
  gcongr
  · exact timeFactor_le ht₀ hp.1
  · exact hp.2

theorem summable_box_majorant {ℓ : ℝ} (hℓ : 0 < ℓ) (C : ℝ) :
    Summable (fun n : ℤ => C * Real.exp (-ℓ) ^ n.natAbs) :=
  (hasSum_geom_int (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))).summable.mul_left _

/-- **Uniform convergence on compacts** (Weierstrass M-test). -/
theorem tendstoUniformlyOn_hypKernel {ℓ B t₀ t₁ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 < t₀) :
    TendstoUniformlyOn (fun (s : Finset ℤ) (p : ℝ × ℍ × ℍ) => ∑ n ∈ s, hypTerm ℓ p.1 p.2.1 p.2.2 n)
      (fun p => hypKernel ℓ p.1 p.2.1 p.2.2) atTop (hypBox B t₀ t₁) :=
  tendstoUniformlyOn_tsum (f := fun (n : ℤ) (p : ℝ × ℍ × ℍ) => hypTerm ℓ p.1 p.2.1 p.2.2 n)
    (summable_box_majorant hℓ (Real.exp t₁ / (4 * π * t₀) * Real.exp B)) fun n p hp => by
    rw [Real.norm_of_nonneg (hypTerm_nonneg (ht₀.trans_le hp.1.1) _ _ n)]
    exact hypTerm_le_box hℓ ht₀ hp n

theorem continuousAt_hypTerm (ℓ : ℝ) (n : ℤ) {p : ℝ × ℍ × ℍ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℍ × ℍ => hypTerm ℓ q.1 q.2.1 q.2.2 n) p := by
  unfold hypTerm
  have hg : Continuous (fun q : ℝ × ℍ × ℍ => (q.1, dist q.2.1 (dil ℓ n q.2.2))) :=
    continuous_fst.prodMk (continuous_snd.fst.dist ((continuous_dil ℓ n).comp continuous_snd.snd))
  have hK := continuousAt_heatKernel (p := (p.1, dist p.2.1 (dil ℓ n p.2.2))) hp
  exact hK.comp (f := fun q : ℝ × ℍ × ℍ => (q.1, dist q.2.1 (dil ℓ n q.2.2))) hg.continuousAt

theorem continuousOn_hypKernel_box {ℓ B t₀ t₁ : ℝ} (hℓ : 0 < ℓ) (ht₀ : 0 < t₀) :
    ContinuousOn (fun p : ℝ × ℍ × ℍ => hypKernel ℓ p.1 p.2.1 p.2.2) (hypBox B t₀ t₁) :=
  continuousOn_tsum (f := fun (n : ℤ) (p : ℝ × ℍ × ℍ) => hypTerm ℓ p.1 p.2.1 p.2.2 n)
    (fun n p hp => (continuousAt_hypTerm ℓ n (ht₀.trans_le hp.1.1)).continuousWithinAt)
    (summable_box_majorant hℓ (Real.exp t₁ / (4 * π * t₀) * Real.exp B)) fun n p hp => by
      rw [Real.norm_of_nonneg (hypTerm_nonneg (ht₀.trans_le hp.1.1) _ _ n)]
      exact hypTerm_le_box hℓ ht₀ hp n

theorem continuous_logImDiff :
    Continuous (fun q : ℝ × ℍ × ℍ => Real.log q.2.1.im - Real.log q.2.2.im) := by
  have h1 : Continuous (fun q : ℝ × ℍ × ℍ => q.2.1.im) := UpperHalfPlane.continuous_im.comp
    continuous_snd.fst
  have h2 : Continuous (fun q : ℝ × ℍ × ℍ => q.2.2.im) := UpperHalfPlane.continuous_im.comp
    continuous_snd.snd
  exact (h1.log fun q => q.2.1.im_pos.ne').sub (h2.log fun q => q.2.2.im_pos.ne')

theorem hypBox_mem_nhds {p : ℝ × ℍ × ℍ} (hp : 0 < p.1) :
    hypBox (|Real.log p.2.1.im - Real.log p.2.2.im| + 1) (p.1 / 2) (2 * p.1) ∈ 𝓝 p := by
  have h1 : ∀ᶠ q : ℝ × ℍ × ℍ in 𝓝 p, q.1 ∈ Icc (p.1 / 2) (2 * p.1) :=
    (continuous_fst.tendsto p).eventually (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : ∀ᶠ q : ℝ × ℍ × ℍ in 𝓝 p, |Real.log q.2.1.im - Real.log q.2.2.im| <
      |Real.log p.2.1.im - Real.log p.2.2.im| + 1 :=
    (continuous_logImDiff.abs.tendsto p).eventually_lt_const (by linarith)
  filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1, hq2.le⟩

/-- Joint continuity of `K_ℓ` on `(0, ∞) × ℍ × ℍ`. -/
theorem continuousAt_hypKernel {ℓ : ℝ} (hℓ : 0 < ℓ) {p : ℝ × ℍ × ℍ} (hp : 0 < p.1) :
    ContinuousAt (fun q : ℝ × ℍ × ℍ => hypKernel ℓ q.1 q.2.1 q.2.2) p :=
  (continuousOn_hypKernel_box hℓ (by linarith : 0 < p.1 / 2)).continuousAt (hypBox_mem_nhds hp)

end ArithCoh.Jorgenson.ModelHeat
