module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderGaussianOrbit
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Convergent spin periodization over the actual cylinder deck group

This constructs the orbital series and proves convergence from an explicit Gaussian
bound on a supplied upper-half-plane kernel. It does not construct that kernel or
assume that the resulting series is the heat operator. Those remain D3 obligations.
-/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

theorem hyperbolicDilation_add (ℓ s t : ℝ) (z : UpperHalfPlane) :
    hyperbolicDilation ℓ (s + t) z = hyperbolicDilation ℓ s (hyperbolicDilation ℓ t z) := by
  apply UpperHalfPlane.ext
  change (Real.exp (ℓ * (s + t)) : ℂ) * z =
    (Real.exp (ℓ * s) : ℂ) * ((Real.exp (ℓ * t) : ℂ) * z)
  rw [mul_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]

def spinDeckPhase (n : ℤ) : ℂ := (-1 : ℂ) ^ n

theorem spinDeckPhase_norm (n : ℤ) : ‖spinDeckPhase n‖ = 1 := by
  simp [spinDeckPhase, norm_zpow]

def spinPeriodization (ℓ : ℝ) (K : UpperHalfPlane → UpperHalfPlane → ℂ)
    (z w : UpperHalfPlane) : ℂ :=
  ∑' n : ℤ, spinDeckPhase n * K z (hyperbolicDilation ℓ n w)

/-- The Gaussian envelope is summable on the actual deck orbit of arbitrary points. -/
theorem gaussian_dilation_summable {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (z w : UpperHalfPlane) {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-a * dist z (hyperbolicDilation ℓ n w) ^ 2)) := by
  conv => arg 1; ext n; rw [← point_coordinates hℓ z, ← point_coordinates hℓ w]
  exact hyperbolic_deck_gaussian_summable hℓ _ _ _ _ ha

/-- Absolute convergence is proved, not postulated as a periodization interface. -/
theorem spinPeriodization_summable {ℓ : ℝ} (hℓ : ℓ ≠ 0)
    (K : UpperHalfPlane → UpperHalfPlane → ℂ) {C a : ℝ} (ha : 0 < a)
    (hK : ∀ z w, ‖K z w‖ ≤ C * Real.exp (-a * dist z w ^ 2)) (z w : UpperHalfPlane) :
    Summable (fun n : ℤ => spinDeckPhase n * K z (hyperbolicDilation ℓ n w)) := by
  apply Summable.of_norm
  have hh := (gaussian_dilation_summable hℓ z w ha).mul_left C
  apply hh.of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  simpa only [norm_mul, spinDeckPhase_norm, one_mul] using hK z (hyperbolicDilation ℓ n w)

theorem spinDeckPhase_add_one (n : ℤ) : spinDeckPhase (n + 1) = -spinDeckPhase n := by
  simp only [spinDeckPhase, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, mul_neg_one]

/-- The actual orbital sum descends with the antiperiodic spin monodromy. -/
theorem spinPeriodization_deck_right (ℓ : ℝ) (K : UpperHalfPlane → UpperHalfPlane → ℂ)
    (z w : UpperHalfPlane) :
    spinPeriodization ℓ K z (hyperbolicDilation ℓ 1 w) = -spinPeriodization ℓ K z w := by
  unfold spinPeriodization
  calc
    _ = ∑' n : ℤ, -(spinDeckPhase (n + 1) * K z (hyperbolicDilation ℓ (n + 1) w)) := by
      apply tsum_congr
      intro n
      rw [← hyperbolicDilation_add]
      simp only [spinDeckPhase_add_one, neg_mul, neg_neg]
    _ = -(∑' n : ℤ, spinDeckPhase (n + 1) * K z (hyperbolicDilation ℓ (n + 1) w)) := tsum_neg
    _ = _ := by
      apply congrArg Neg.neg
      simpa using ((Equiv.addRight (1 : ℤ)).tsum_eq
        (fun n : ℤ => spinDeckPhase n * K z (hyperbolicDilation ℓ n w)))

theorem spinPeriodization_deck_diagonal (ℓ : ℝ) (K : UpperHalfPlane → UpperHalfPlane → ℂ)
    (hK : ∀ z w, K (hyperbolicDilation ℓ 1 z) (hyperbolicDilation ℓ 1 w) = K z w)
    (z w : UpperHalfPlane) :
    spinPeriodization ℓ K (hyperbolicDilation ℓ 1 z) (hyperbolicDilation ℓ 1 w) =
      spinPeriodization ℓ K z w := by
  apply tsum_congr
  intro n
  have hc : hyperbolicDilation ℓ n (hyperbolicDilation ℓ 1 w) =
      hyperbolicDilation ℓ 1 (hyperbolicDilation ℓ n w) := by
    rw [← hyperbolicDilation_add, ← hyperbolicDilation_add, add_comm]
  rw [hc, hK]

theorem spinPeriodization_deck_left (ℓ : ℝ) (K : UpperHalfPlane → UpperHalfPlane → ℂ)
    (hK : ∀ z w, K (hyperbolicDilation ℓ 1 z) (hyperbolicDilation ℓ 1 w) = K z w)
    (z w : UpperHalfPlane) :
    spinPeriodization ℓ K (hyperbolicDilation ℓ 1 z) w = -spinPeriodization ℓ K z w := by
  have hh := spinPeriodization_deck_right ℓ K (hyperbolicDilation ℓ 1 z) w
  rw [spinPeriodization_deck_diagonal ℓ K hK] at hh
  simpa only [neg_neg] using (congrArg Neg.neg hh).symm

end ArithCoh.Jorgenson.Degeneration.Cylinder
