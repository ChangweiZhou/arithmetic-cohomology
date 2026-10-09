import RequestProject.DRR.Noether.Comparison
import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine

/-!
# Numerical Noether from a powered integral comparison

An integral comparison on a nonzero tensor power suffices for an arithmetic
degree identity. Its scalar `b` need not have a root in the number field.
All lattices and metrics below are tensor powers of the original input
lines. The exact ledger retains the finite discrepancy and the norm of the
same powered map. Integral identification removes the finite discrepancy;
an isometry removes the infinite discrepancy. A supplied norm correction
is retained explicitly in the numerical formula.

This file constructs no geometric comparison, EFiM or Adams--Riemann--Roch
map, boundary gluing, or Quillen norm calculation.
-/

set_option autoImplicit false
noncomputable section
open NumberField ArithCoh.Parshin
open scoped BigOperators nonZeroDivisors

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

/-- Finite discrepancy of multiplication by `b` on the actual tensor powers. -/
def poweredFiniteDefect (L M : MetrizedFractionalLine K) (N : ℕ) (b : K) : ℝ :=
  finiteDefect (L.tensorPower N) (M.tensorPower N) b

/-- Norm discrepancy of the same powered map at an infinite place. -/
def poweredInfiniteDefect (L M : MetrizedFractionalLine K) (N : ℕ) (b : K)
    (w : InfinitePlace K) : ℝ :=
  infiniteDefect (L.tensorPower N) (M.tensorPower N) b w

theorem poweredInfiniteDefect_eq (L M : MetrizedFractionalLine K) (N : ℕ) (b : K)
    (w : InfinitePlace K) :
    poweredInfiniteDefect L M N b w =
      Real.log (w b) + (N : ℝ) * (M.logMetric w - L.logMetric w) := by
  unfold poweredInfiniteDefect infiniteDefect
  rw [PrymCorrelatedPacket.tensorPower_logMetric,
    PrymCorrelatedPacket.tensorPower_logMetric]
  ring

/-- The product formula gives the powered ledger without choosing a root of `b`. -/
theorem powered_degree_difference (L M : MetrizedFractionalLine K) (N : ℕ)
    (b : K) (hb : b ≠ 0) :
    (N : ℝ) * (M.degree - L.degree) = poweredFiniteDefect L M N b -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * poweredInfiniteDefect L M N b w := by
  have h := degree_difference (L.tensorPower N) (M.tensorPower N) b hb
  simpa only [MetrizedFractionalLine.tensorPower_degree, poweredFiniteDefect,
    poweredInfiniteDefect, mul_sub] using h

theorem poweredFiniteDefect_eq_zero (L M : MetrizedFractionalLine K)
    (N : ℕ) (b : K) (hb : b ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ b * L.lattice ^ N = M.lattice ^ N) :
    poweredFiniteDefect L M N b = 0 := by
  apply finiteDefect_eq_zero _ _ b hb
  simpa only [PrymCorrelatedPacket.tensorPower_lattice] using hlattice

/-- Noether's exact powered ledger, with both comparison discrepancies visible. -/
theorem noether_powered_degree_ledger (lambda kappa boundary : MetrizedFractionalLine K)
    (N : ℕ) (b : K) (hb : b ≠ 0) :
    (N : ℝ) * (12 * lambda.degree) =
      (N : ℝ) * (kappa.degree + boundary.degree) -
        poweredFiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) N b +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          poweredInfiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) N b w := by
  have h := powered_degree_difference (lambda.tensorPower 12) (kappa.tensor boundary) N b hb
  rw [MetrizedFractionalLine.tensor_degree, MetrizedFractionalLine.tensorPower_degree] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

/-- The finite hypothesis identifies explicit tensor powers of the original fractional lattices. -/
theorem noether_powered_finiteDefect_eq_zero
    (lambda kappa boundary : MetrizedFractionalLine K) (N : ℕ)
    (b : K) (hb : b ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ b *
      lambda.lattice ^ (12 * N) = (kappa.lattice * boundary.lattice) ^ N) :
    poweredFiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) N b = 0 := by
  apply poweredFiniteDefect_eq_zero _ _ N b hb
  simpa only [PrymCorrelatedPacket.tensorPower_lattice,
    MetrizedFractionalLine.tensor, ← pow_mul] using hlattice

/-- Integral powered comparison leaves its actual archimedean norm in the formula. -/
theorem noether_degree_of_powered_integral_comparison
    (lambda kappa boundary : MetrizedFractionalLine K) {N : ℕ} (hN : N ≠ 0)
    (b : K) (hb : b ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ b *
      lambda.lattice ^ (12 * N) = (kappa.lattice * boundary.lattice) ^ N) :
    12 * lambda.degree = kappa.degree + boundary.degree +
      (∑ w : InfinitePlace K, (w.mult : ℝ) *
        poweredInfiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) N b w) / N := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have h := noether_powered_degree_ledger lambda kappa boundary N b hb
  rw [noether_powered_finiteDefect_eq_zero lambda kappa boundary N b hb hlattice,
    sub_zero] at h
  apply (mul_left_cancel₀ hn)
  rw [mul_add, mul_div_cancel₀ _ hn]
  exact h

/-- A proved norm correction of the powered map survives cancellation of its power. -/
theorem noether_degree_of_powered_integral_norm
    (lambda kappa boundary : MetrizedFractionalLine K) {N : ℕ} (hN : N ≠ 0)
    (b : K) (hb : b ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ b *
      lambda.lattice ^ (12 * N) = (kappa.lattice * boundary.lattice) ^ N)
    (a : InfinitePlace K → ℝ)
    (hmetric : ∀ w : InfinitePlace K,
      Real.log (w b) + (N : ℝ) * (kappa.logMetric w + boundary.logMetric w) =
        (N : ℝ) * (12 * lambda.logMetric w + a w)) :
    12 * lambda.degree = kappa.degree + boundary.degree +
      ∑ w : InfinitePlace K, (w.mult : ℝ) * a w := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hm : ∀ w : InfinitePlace K,
      poweredInfiniteDefect (lambda.tensorPower 12) (kappa.tensor boundary) N b w =
        (N : ℝ) * a w := by
    intro w
    rw [poweredInfiniteDefect_eq, PrymCorrelatedPacket.tensorPower_logMetric]
    change Real.log (w b) + (N : ℝ) *
      (kappa.logMetric w + boundary.logMetric w - (12 : ℝ) * lambda.logMetric w) = _
    have h := hmetric w
    nlinarith
  rw [noether_degree_of_powered_integral_comparison lambda kappa boundary hN b hb hlattice]
  simp_rw [hm]
  have hsum : (∑ w : InfinitePlace K, (w.mult : ℝ) * ((N : ℝ) * a w)) =
      (N : ℝ) * ∑ w : InfinitePlace K, (w.mult : ℝ) * a w := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    ring
  rw [hsum, mul_div_cancel_left₀ _ hn]

/-- An actual isometry on a nonzero tensor power proves numerical Noether.
There is no generic Mumford map, unit scalar, or root of `b` among the premises. -/
theorem noether_degree_of_powered_integral_isometry
    (lambda kappa boundary : MetrizedFractionalLine K) {N : ℕ} (hN : N ≠ 0)
    (b : K) (hb : b ≠ 0)
    (hlattice : FractionalIdeal.spanSingleton (𝓞 K)⁰ b *
      lambda.lattice ^ (12 * N) = (kappa.lattice * boundary.lattice) ^ N)
    (hmetric : ∀ w : InfinitePlace K,
      Real.log (w b) + (N : ℝ) * (kappa.logMetric w + boundary.logMetric w) =
        (N : ℝ) * (12 * lambda.logMetric w)) :
    12 * lambda.degree = kappa.degree + boundary.degree := by
  have h := noether_degree_of_powered_integral_norm lambda kappa boundary hN b hb hlattice
    (fun _ => 0) (by simpa only [add_zero] using hmetric)
  simpa only [mul_zero, Finset.sum_const_zero, add_zero] using h

end ArithCoh.DRR.Noether
