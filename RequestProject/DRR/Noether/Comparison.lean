import RequestProject.DRR.Noether.Boundary

/-!
# Arithmetic Noether with the finite and infinite comparison defects exposed

A nonzero generic scalar determines a map between two actual fractional
lines. Its finite lattice defect and infinite norm defect give their exact
degree difference by the proved number-field product formula. Integral
lattice identification kills the first defect; an actual isometry kills the
second. Neither identification is inferred from an equality in `Pic O_K`.

For `L = λ^12` and `M = κ ⊗ O(Δ)`, the resulting Noether ledger is exact and
retains both defects. This file does not construct the global Mumford section
or its analytic isometry. It makes the inputs required for that construction
precise, rather than assuming the numerical Noether formula.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- Finite discrepancy of the generic multiplication map `x ↦ c*x`. -/
def finiteDefect (L M : MetrizedFractionalLine K) (c : K) : ℝ :=
  Real.log (|Algebra.norm ℚ c| : ℚ) +
    Real.log (FractionalIdeal.absNorm L.lattice : ℝ) -
    Real.log (FractionalIdeal.absNorm M.lattice : ℝ)

/-- Log norm of the generic multiplication map at an infinite place. -/
def infiniteDefect (L M : MetrizedFractionalLine K) (c : K)
    (w : InfinitePlace K) : ℝ :=
  Real.log (w c) + M.logMetric w - L.logMetric w

/-- The degree ledger follows from the product formula for the actual scalar. -/
theorem degree_difference (L M : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0) :
    M.degree - L.degree = finiteDefect L M c -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * infiniteDefect L M c w := by
  unfold MetrizedFractionalLine.degree finiteDefect infiniteDefect
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [log_norm_eq_infinite_sum hc]
  ring

/-- Equality of the actual integral image lattice makes the finite defect zero. -/
theorem finiteDefect_eq_zero (L M : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice = M.lattice) :
    finiteDefect L M c = 0 := by
  unfold finiteDefect
  rw [← hlattice, map_mul, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul,
    Real.log_mul]
  · ring
  · exact_mod_cast (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hc))
  · exact ne_of_gt L.norm_pos

/-- A genuine isometry identifies degrees after integral lattice identification. -/
theorem degree_eq_of_isometry (L M : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c * L.lattice = M.lattice)
    (hmetric : ∀ w : InfinitePlace K, Real.log (w c) + M.logMetric w = L.logMetric w) :
    M.degree = L.degree := by
  have h := degree_difference L M c hc
  rw [finiteDefect_eq_zero L M c hc hlattice] at h
  have hm : ∀ w, infiniteDefect L M c w = 0 := fun w => by
    unfold infiniteDefect
    rw [hmetric w, sub_self]
  simp only [hm, mul_zero, Finset.sum_const_zero, sub_zero] at h
  exact sub_eq_zero.mp h

/-- The complete Noether expression, before suppressing either comparison defect. -/
theorem noether_degree_ledger (lambda kappa boundary : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0) :
    12 * lambda.degree = kappa.degree + boundary.degree -
      finiteDefect (lambda.tensorPower 12) (kappa.tensor boundary) c +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) c w := by
  have h := degree_difference (lambda.tensorPower 12) (kappa.tensor boundary) c hc
  rw [MetrizedFractionalLine.tensor_degree, MetrizedFractionalLine.tensorPower_degree] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

/-- Integral Mumford realization removes only the finite defect. -/
theorem noether_degree_of_integral_comparison
    (lambda kappa boundary : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      (lambda.tensorPower 12).lattice = (kappa.tensor boundary).lattice) :
    12 * lambda.degree = kappa.degree + boundary.degree +
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        infiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) c w := by
  rw [noether_degree_ledger lambda kappa boundary c hc,
    finiteDefect_eq_zero _ _ c hc hlattice, sub_zero]

/-- Numerical Noether follows from an actual integral isometry, not a Picard-class equality. -/
theorem noether_degree_of_integral_isometry
    (lambda kappa boundary : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ c *
      (lambda.tensorPower 12).lattice = (kappa.tensor boundary).lattice)
    (hmetric : ∀ w : InfinitePlace K,
      Real.log (w c) + (kappa.tensor boundary).logMetric w =
        (lambda.tensorPower 12).logMetric w) :
    12 * lambda.degree = kappa.degree + boundary.degree := by
  have h := degree_eq_of_isometry (lambda.tensorPower 12) (kappa.tensor boundary)
    c hc hlattice hmetric
  simpa only [MetrizedFractionalLine.tensor_degree,
    MetrizedFractionalLine.tensorPower_degree, Nat.cast_ofNat] using h.symm

end ArithCoh.DRR.Noether
