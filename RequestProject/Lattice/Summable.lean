module

public import RequestProject.Lattice.Dual

/-!
# T.01: summability of Gaussian lattice sums
-/

@[expose] public section

noncomputable section

open Module Submodule Real Filter Topology

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Elementary bound: for `x ≥ 1`, `x^(2k) e^{-c x²} ≤ (n!/cⁿ) x^(2k-2n)`. -/
lemma pow_mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 1 ≤ x) (k n : ℕ) :
    x ^ (2 * k) * Real.exp (-c * x ^ 2) ≤
      (n.factorial / c ^ n) * x ^ ((2 * k : ℝ) - 2 * n) := by
  have hx0 : 0 < x := by linarith
  have h1 : (c * x ^ 2) ^ n / n.factorial ≤ Real.exp (c * x ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have hpos : 0 < (c * x ^ 2) ^ n := by positivity
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h2 : Real.exp (-c * x ^ 2) ≤ n.factorial / (c * x ^ 2) ^ n := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hpos]
    rw [div_le_iff₀ hfac] at h1
    linarith
  have h3 : x ^ ((2 * k : ℝ) - 2 * n) = x ^ (2 * k) / x ^ (2 * n) := by
    rw [Real.rpow_sub hx0]
    norm_cast
  rw [h3]
  calc x ^ (2 * k) * Real.exp (-c * x ^ 2)
      ≤ x ^ (2 * k) * (n.factorial / (c * x ^ 2) ^ n) := by gcongr
    _ = (n.factorial / c ^ n) * (x ^ (2 * k) / x ^ (2 * n)) := by
      rw [mul_pow, ← pow_mul]; field_simp

variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma finite_norm_lt (R : ℝ) : Set.Finite {v : Λ | ‖(v : V)‖ < R} := by
  have := ZSpan.setFinite_inter (latticeBasis Λ) (s := Metric.ball (0 : V) R)
    Metric.isBounded_ball
  rw [span_latticeBasis] at this
  have hinj : Set.InjOn (fun v : Λ => (v : V)) {v : Λ | ‖(v : V)‖ < R} :=
    fun a _ b _ h => Subtype.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine this.subset ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨by simpa using hv, v.2⟩

/-- **T.01** (summability): for `a > 0` and every `k`, the series
`∑_{v ∈ Λ} (1 + ‖v‖^{2k}) e^{-π a ‖v‖²}` converges. -/
theorem summable_gaussian_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable fun v : Λ => (1 + ‖(v : V)‖ ^ (2 * k)) * Real.exp (-π * a * ‖(v : V)‖ ^ 2) := by
  set d := finrank ℤ Λ
  set n := k + d + 1
  have hc : 0 < π * a := by positivity
  have hs := ZLattice.summable_norm_rpow Λ (-(d + 1 : ℝ)) (by linarith)
  refine Summable.of_norm_bounded_eventually (hs.mul_left (2 * (n.factorial / (π * a) ^ n))) ?_
  have hfin := finite_norm_lt Λ 1
  filter_upwards [hfin.compl_mem_cofinite] with v hv
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_lt] at hv
  have hx : 1 ≤ ‖(v : V)‖ := hv
  have key := pow_mul_exp_neg_le hc hx k n
  have hpow1 : 1 ≤ ‖(v : V)‖ ^ (2 * k) := one_le_pow₀ hx
  have hexp : 0 < Real.exp (-π * a * ‖(v : V)‖ ^ 2) := Real.exp_pos _
  have hrp : ‖(v : V)‖ ^ ((2 * k : ℝ) - 2 * n) ≤ ‖(v : V)‖ ^ (-(d + 1 : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le hx
    simp only [n]; push_cast; linarith
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hnormv : ‖v‖ = ‖(v : V)‖ := rfl
  rw [hnormv]
  have hfac : (0 : ℝ) ≤ n.factorial / (π * a) ^ n := by positivity
  calc (1 + ‖(v : V)‖ ^ (2 * k)) * Real.exp (-π * a * ‖(v : V)‖ ^ 2)
      ≤ 2 * (‖(v : V)‖ ^ (2 * k) * Real.exp (-(π * a) * ‖(v : V)‖ ^ 2)) := by
        have hexp' : 0 < Real.exp (-(π * a) * ‖(v : V)‖ ^ 2) := Real.exp_pos _
        rw [neg_mul]; nlinarith [mul_le_mul_of_nonneg_right hpow1 hexp'.le]
    _ ≤ 2 * ((n.factorial / (π * a) ^ n) * ‖(v : V)‖ ^ ((2 * k : ℝ) - 2 * n)) := by gcongr
    _ ≤ 2 * (n.factorial / (π * a) ^ n) * ‖(v : V)‖ ^ (-(d + 1 : ℝ)) := by
        rw [mul_assoc]; gcongr

/-- The Gaussian series `∑_{v ∈ Λ} e^{-π a ‖v‖²}` converges for `a > 0`. -/
theorem summable_gaussian {a : ℝ} (ha : 0 < a) :
    Summable fun v : Λ => Real.exp (-π * a * ‖(v : V)‖ ^ 2) := by
  refine (summable_gaussian_moment Λ ha 0).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
  intro v
  have := Real.exp_pos (-π * a * ‖(v : V)‖ ^ 2)
  simp only [mul_zero, pow_zero]
  linarith

theorem summable_gaussian_moment' {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable fun v : Λ => ‖(v : V)‖ ^ (2 * k) * Real.exp (-π * a * ‖(v : V)‖ ^ 2) := by
  refine (summable_gaussian_moment Λ ha k).of_nonneg_of_le (fun _ => by positivity) ?_
  intro v
  have := Real.exp_pos (-π * a * ‖(v : V)‖ ^ 2)
  nlinarith

lemma theta_pos {t : ℝ} (ht : 0 < t) : 0 < theta Λ t := by
  unfold theta
  exact (summable_gaussian Λ ht).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- The zero vector contributes `1`, so `Θ_Λ(t) ≥ 1`. -/
lemma one_le_theta {t : ℝ} (ht : 0 < t) : 1 ≤ theta Λ t := by
  unfold theta
  have h := (summable_gaussian Λ ht).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  simpa using h

end ArithCoh
