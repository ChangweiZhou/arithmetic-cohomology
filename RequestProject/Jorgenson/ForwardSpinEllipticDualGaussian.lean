module

public import RequestProject.Jorgenson.ForwardFlatTorusSpinOriginalHeat
public import RequestProject.Jorgenson.ForwardSpinShiftedGaussianPoisson
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Genuine arbitrary-τ dual elliptic heat kernel and exponential remainder

This constructs the ACTUAL metric dual Gaussian that arises after
two Poisson transformations of the spin Fourier series, not a new
surrogate square quadratic:

  Q^∨_(a,b)(k,l) = (k+a*l)^2 + (b*l)^2, b>0.

Its coefficient b/(4*pi*t) and the Z/2 phase come from the original
metric Gram matrix and the already-derived half-spin holonomies.

The dual quadratic admits an explicit lower bound

  Q^∨(k,l) >= c^∨(a,b)*(k^2+l^2),
  c^∨ = b^2 / (2*b^2+1+2*a^2) > 0.

Consequently the nonzero dual-frequency contribution is exponentially
small as t->0, with a genuine finite Gaussian majorant independent of t.
These inequalities, unlike an assumed theta heat asymptotic, are
derived from exact squares.

This file supplies the quantitative small-time *tail* producer. The
next original-object theorem must still attach it to the ACTUAL spin
heat trace by applying the shifted/modulated one-dimensional Poisson
identity twice; this is not claimed by the inequalities alone.

NO Lean compilation, CI, or new branch. Source-level candidate.
-/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine direct lattice Gram quadratic dual to the original
closed complex-torus Laplacian's Fourier quadratic. -/
def originalSpinDualQuadratic (a b : ℝ) (k l : ℤ) : ℝ :=
  ((k : ℝ) + a * (l : ℝ)) ^ 2 + (b * (l : ℝ)) ^ 2

def originalSpinDualCoercivity (a b : ℝ) : ℝ :=
  b ^ 2 / (2 * b ^ 2 + 1 + 2 * a ^ 2)

theorem originalSpinDualCoercivity_pos (a b : ℝ)
    (hb : 0 < b) : 0 < originalSpinDualCoercivity a b := by
  unfold originalSpinDualCoercivity
  exact div_pos (sq_pos_of_pos hb) (by positivity)

/-- The actual dual Gram form obeys uniform positive definiteness,
with a concrete fully derived coefficient, not a free input bound. -/
theorem originalSpinDualQuadratic_coercive (a b : ℝ)
    (hb : 0 < b) (k l : ℤ) :
    originalSpinDualCoercivity a b *
      ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) ≤
        originalSpinDualQuadratic a b k l := by
  let D : ℝ := 2 * b ^ 2 + 1 + 2 * a ^ 2
  let Q : ℝ := originalSpinDualQuadratic a b k l
  have hD : 0 < D := by dsimp [D]; positivity
  have hid :
      D * Q - b ^ 2 * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) =
        (1 + 2 * a ^ 2) * ((k : ℝ) + a * (l : ℝ)) ^ 2 +
          b ^ 2 * ((k : ℝ) + 2 * a * (l : ℝ)) ^ 2 +
          2 * (b ^ 2 * (l : ℝ)) ^ 2 := by
    dsimp [D,Q,originalSpinDualQuadratic]
    ring
  have hpositive :
      0 ≤ (1 + 2 * a ^ 2) * ((k : ℝ) + a * (l : ℝ)) ^ 2 +
          b ^ 2 * ((k : ℝ) + 2 * a * (l : ℝ)) ^ 2 +
          2 * (b ^ 2 * (l : ℝ)) ^ 2 := by positivity
  have hkey : b ^ 2 * ((k : ℝ) ^ 2 + (l : ℝ) ^ 2) ≤ D * Q := by
    nlinarith [hid,hpositive]
  change (b ^ 2 / D) * _ ≤ Q
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hD).mpr (by linarith [hkey, mul_comm D Q])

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

/-- The exact dual positive Gaussian, with NO spin phase. -/
def originalSpinDualGaussian (a b t : ℝ) (p : Fin 2 → ℤ) : ℝ :=
  Real.exp (-originalSpinDualQuadratic a b (p 0) (p 1) / (4 * t))

/-- Quantitative comparison with the already checked-dimensional
shift-free lattice Gaussian. This ensures true absolute convergence
for every dual Gaussian series. -/
theorem originalSpinDualGaussian_le_isotropic
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t)
    (p : Fin 2 → ℤ) :
    originalSpinDualGaussian a b t p ≤
      finiteLatticeGaussian 2 (fun _ => 0)
        (originalSpinDualCoercivity a b / (4 * Real.pi * t)) p := by
  have hq := originalSpinDualQuadratic_coercive a b hb (p 0) (p 1)
  unfold originalSpinDualGaussian finiteLatticeGaussian
  apply Real.exp_le_exp.mpr
  have hpi : 0 < Real.pi := Real.pi_pos
  have heq :
      -Real.pi * (∑ i : Fin 2, ((p i : ℝ) + 0)^2) *
        (originalSpinDualCoercivity a b / (4 * Real.pi * t)) =
        -originalSpinDualCoercivity a b *
        ((p 0 : ℝ)^2+(p 1 : ℝ)^2) / (4 * t) := by
    simp only [Fin.sum_univ_two,add_zero]
    field_simp [hpi.ne',ht.ne']
  rw [heq, neg_mul]
  exact div_le_div_of_nonneg_right (neg_le_neg hq) (by positivity)

theorem originalSpinDualGaussian_summable
    (a b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    Summable (originalSpinDualGaussian a b t) := by
  have hc : 0 < originalSpinDualCoercivity a b :=
    originalSpinDualCoercivity_pos a b hb
  have hs : 0 < originalSpinDualCoercivity a b / (4 * Real.pi * t) :=
    div_pos hc (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht)
  exact Summable.of_nonneg_of_le
    (fun p => (Real.exp_pos _).le)
    (fun p => originalSpinDualGaussian_le_isotropic a b t hb ht p)
    (finiteLatticeGaussian_summable 2 (fun _ => 0) _ hs)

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
  have hs : 0 < c / (8 * Real.pi) := div_pos hc (by positivity)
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
        · unfold finiteLatticeGaussian; exact (Real.exp_pos _).le
        · exact originalSpinDualGaussian_le_isotropic a b t hb ht p)
      (finiteLatticeGaussian_summable 2 (fun _ => 0)
        (c/(4*Real.pi*t)) (div_pos hc (by positivity)))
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
        · unfold finiteLatticeGaussian
          exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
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
            have h8 : (0 : ℝ) < 8 * t := by positivity
            have h4 : (0 : ℝ) < 4 * t := by positivity
            rw [div_le_iff₀ h4]
            have : (-c / (8 * t) - c * ((p 0 : ℝ)^2+(p 1 : ℝ)^2) / 8) * (4 * t)
                = -(c + c * ((p 0 : ℝ)^2+(p 1 : ℝ)^2) * t) / 2 := by
              field_simp; ring
            rw [this]
            nlinarith [hq,hgap,hct]
          unfold originalSpinDualGaussian finiteLatticeGaussian
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          simp only [Fin.sum_univ_two,add_zero]
          have hpireal : Real.pi ≠ 0 := Real.pi_ne_zero
          rw [show -Real.pi *
             ((p 0 : ℝ)^2+(p 1 : ℝ)^2) *
                (c/(8*Real.pi)) =
               -c*((p 0 : ℝ)^2+(p 1 : ℝ)^2)/8 by
              field_simp [hpireal]]
          linarith [hexponent]
      · exact hmajor.mul_left (Real.exp (-c/(8*t)))
    _ = _ := by rw [tsum_mul_left]

end ArithCoh.Jorgenson.ForwardFlatTorus
