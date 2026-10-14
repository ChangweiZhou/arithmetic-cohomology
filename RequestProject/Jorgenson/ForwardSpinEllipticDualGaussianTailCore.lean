module

public import RequestProject.Jorgenson.ForwardSpinEllipticDualGaussianCore
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact five-declaration original dual-lattice gap and tail extraction.
The named Gaussian, punctured integer lattice and quantitative constants are
unchanged. One explicit denominator normalization is recorded separately.
UNCOMPILED source proposal; no large-time, Mellin or determinant claim. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Every nonzero original integer dual-frequency has squared
Euclidean length at least one, with NO real-lattice gap hypothesis. -/
theorem originalDualNonzero_integer_norm_ge_one
    (p : Fin 2 → ℤ) (hp : p ≠ 0) :
    1 ≤ (p 0 : ℝ) ^ 2 + (p 1 : ℝ) ^ 2 := by
  have hn : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have hc (z : ℤ) (hz : z ≠ 0) :
      (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have hi : (1 : ℤ) ≤ z ^ 2 :=
      Int.add_one_le_iff.mpr (sq_pos_of_ne_zero hz)
    exact_mod_cast hi
  rcases hn with h0 | h1
  · linarith [hc (p 0) h0, sq_nonneg (p 1 : ℝ)]
  · linarith [hc (p 1) h1, sq_nonneg (p 0 : ℝ)]

/-- The dual Gram form has an explicit positive gap on the punctured
integer lattice, matching the actual single zero mode. -/
theorem originalSpinDualQuadratic_nonzero_gap
    (a b : ℝ) (hb : 0 < b) (p : Fin 2 → ℤ) (hp : p ≠ 0) :
    originalSpinDualCoercivity a b ≤
      originalSpinDualQuadratic a b (p 0) (p 1) := by
  have hc := originalSpinDualQuadratic_coercive a b hb (p 0) (p 1)
  have hN := originalDualNonzero_integer_norm_ge_one p hp
  have hd := originalSpinDualCoercivity_pos a b hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hN) hd.le]

/-- A source-level quantitative nonzero-dual-mode tail.
It is defined as a genuine summable Z² series with the origin
removed term-by-term, NOT as an unspecified error constant. -/
def originalSpinDualHeatTail (a b t : ℝ) : ℝ :=
  ∑' p : Fin 2 → ℤ,
    if p = 0 then 0 else originalSpinDualGaussian a b t p

theorem originalSpinDualHeatTail_nonneg (a b t : ℝ) :
    0 ≤ originalSpinDualHeatTail a b t := by
  unfold originalSpinDualHeatTail
  exact tsum_nonneg (fun p => by
    split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le)

/-- The exact 1/t decay of the nonzero dual modes is stronger than
any polynomial in t. The constant is the actual finite isotropic
Gaussian at time c^∨/(8*pi). -/
theorem originalSpinDualHeatTail_exponential_bound
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) (ht1 : t ≤ 1) :
    originalSpinDualHeatTail a b t ≤
      Real.exp (-originalSpinDualCoercivity a b / (8*t)) *
        (∑' p : Fin 2 → ℤ,
          finiteLatticeGaussian 2 (fun _ => 0)
            (originalSpinDualCoercivity a b / (8 * Real.pi)) p) := by
  let c := originalSpinDualCoercivity a b
  have hc : 0 < c := originalSpinDualCoercivity_pos a b hb
  have hs : 0 < c / (8 * Real.pi) := by positivity
  have hmajor := finiteLatticeGaussian_summable 2 (fun _ => 0)
    (c/(8*Real.pi)) hs
  have hleft : Summable
      (fun p : Fin 2 → ℤ =>
        if p = 0 then 0 else originalSpinDualGaussian a b t p) := by
    apply Summable.of_nonneg_of_le
      (fun p => by
        split_ifs
        · exact le_rfl
        · exact (Real.exp_pos _).le)
      (fun p => by
        split_ifs with h
        · exact (Real.exp_pos _).le
        · exact originalSpinDualGaussian_le_isotropic a b t hb ht p)
      (finiteLatticeGaussian_summable 2 (fun _ => 0)
        (c/(4*Real.pi*t)) (by positivity))
  unfold originalSpinDualHeatTail
  calc
    (∑' p : Fin 2 → ℤ,
      if p = 0 then 0 else originalSpinDualGaussian a b t p) ≤
        ∑' p : Fin 2 → ℤ,
          Real.exp (-c/(8*t)) *
          finiteLatticeGaussian 2 (fun _ => 0) (c/(8*Real.pi)) p := by
      apply hleft.tsum_le_tsum
      · intro p
        split_ifs with hp
        · exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
        · have hq := originalSpinDualQuadratic_coercive a b hb (p 0) (p 1)
          have hgap := originalSpinDualQuadratic_nonzero_gap a b hb p hp
          have hN : 0 ≤ (p 0 : ℝ)^2+(p 1 : ℝ)^2 :=
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          have hct : c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)*t ≤
              c*((p 0 : ℝ)^2+(p 1 : ℝ)^2) :=
            mul_le_of_le_one_right (mul_nonneg hc.le hN) ht1
          have hexponent :
              -originalSpinDualQuadratic a b (p 0) (p 1)/(4*t) ≤
                -c/(8*t) -c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)/8 := by
            have hdouble :
                c + c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)*t ≤
                  2*originalSpinDualQuadratic a b (p 0) (p 1) := by
              change c*((p 0 : ℝ)^2+(p 1 : ℝ)^2) ≤
                originalSpinDualQuadratic a b (p 0) (p 1) at hq
              change c ≤ originalSpinDualQuadratic a b (p 0) (p 1) at hgap
              linarith [hq,hgap,hct]
            calc
              -originalSpinDualQuadratic a b (p 0) (p 1)/(4*t) =
                  -(2*originalSpinDualQuadratic a b (p 0) (p 1))/(8*t) := by
                field_simp [ht.ne'] <;> ring
              _ ≤ -(c+c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)*t)/(8*t) :=
                div_le_div_of_nonneg_right (neg_le_neg hdouble) (by positivity)
              _ = -c/(8*t) -c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)/8 := by
                field_simp [ht.ne'] <;> ring
          unfold originalSpinDualGaussian finiteLatticeGaussian
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          simp only [Fin.sum_univ_two,add_zero]
          have hpireal : Real.pi ≠ 0 := Real.pi_ne_zero
          rw [show -Real.pi *
             ((p 0 : ℝ)^2+(p 1 : ℝ)^2) *
                (c/(8*Real.pi)) =
               -c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)/8 by
              field_simp [hpireal] <;> ring]
          simpa only [sub_eq_add_neg,neg_div,neg_mul] using hexponent
      · exact hmajor.mul_left (Real.exp (-c/(8*t)))
    _ = _ := by rw [tsum_mul_left]

end ArithCoh.Jorgenson.ForwardFlatTorus
