module

public import RequestProject.Faltings.Calculus.DivisorZetaClassGaussianSummable
public import Mathlib.Tactic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

/-!
# Faltings 1984 p.421: analytic finite-index / coset correction

In summing divisor classes Faltings remarks that not every coset admits
the same preferred representative E orthogonal to exceptional components.
After passing to a finite-index subgroup, class representatives may
instead be in a FINITE UNION of translated Mordell--Weil lattices.
He says the extra terms are harmless and leaves details to the reader.

Here we PROVE the analytic assertion they require:
  For any discrete real Z-lattice L and ANY fixed x in its ambient
  normed real vector space, and any a>0,

      sum_(z in L) exp(-a*||z-x||²) < infinity.

No 'Gaussian summability for translates' or class-uniform envelope is
a premise. The proof is the elementary triangle/square inequality

      ||z-x||² >= 1/2 ||z||² - ||x||²,

followed by the already established UNTRANSLATED lattice Gaussian
summability in DivisorZetaClassGaussianSummable.

Consequently any FINITE union of such cosets has a summable Gaussian
envelope after finite summation. The number-field Picard/divisor-class
finite-index geometry and canonical representative choices remain
separate obligations. This module does not presume a free arithmetic
class group or assert the full original divisor zeta theorem.
Source-level WIP; focused typecheck required.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] (L : Submodule ℤ V) [DiscreteTopology L]

/-- Coercive quadratic estimate for a displaced lattice point.
It uses only the ambient norm triangle inequality, so no Euclidean
inner-product or orthogonal basis choice is being assumed. -/
theorem shifted_norm_square_lower
    (z x : V) :
    ‖z‖^2 ≤ 2*‖z-x‖^2 + 2*‖x‖^2 := by
  have htri : ‖z‖ ≤ ‖z-x‖ + ‖x‖ := by
    calc
      ‖z‖ = ‖(z-x)+x‖ := by simp
      _ ≤ ‖z-x‖ + ‖x‖ := norm_add_le _ _
  have hprod : 0 ≤
      (‖z-x‖ + ‖x‖ - ‖z‖) *
      (‖z-x‖ + ‖x‖ + ‖z‖) :=
    mul_nonneg (sub_nonneg.mpr htri) (by positivity)
  nlinarith [hprod, sq_nonneg (‖z-x‖ - ‖x‖)]

/-- A translated Gaussian is bounded pointwise by an explicitly
constant multiple of an unshifted Gaussian with half the coefficient.
This is the original p.421 finite-coset ANALYTIC estimate. -/
theorem translated_gaussian_le_unshifted
    (a : ℝ) (ha : 0 < a) (z x : V) :
    Real.exp (-a*‖z-x‖^2) ≤
      Real.exp (a*‖x‖^2) * Real.exp (-(a/2)*‖z‖^2) := by
  have hbound := shifted_norm_square_lower z x
  have hscaled := mul_le_mul_of_nonneg_left hbound ha.le
  have hexp :
      -a*‖z-x‖^2 ≤ a*‖x‖^2 - (a/2)*‖z‖^2 := by
    nlinarith
  calc
    Real.exp (-a*‖z-x‖^2) ≤
        Real.exp (a*‖x‖^2 - (a/2)*‖z‖^2) :=
      Real.exp_le_exp.mpr hexp
    _ = Real.exp (a*‖x‖^2) * Real.exp (-(a/2)*‖z‖^2) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- The MISSING finite-index/coset analytic summability is now a
derived statement: it applies to an arbitrary translate x even
when x is NOT a member of L. -/
theorem class_gaussian_summable_on_lattice_translate
    (a : ℝ) (ha : 0 < a) (x : V) :
    Summable (fun z : L =>
      Real.exp (-a*‖(z:V)-x‖^2)) := by
  have ha2 : 0 < a/2 := by positivity
  have hBase :=
    class_gaussian_summable_on_discrete_ZLattice L (a/2) ha2
  have hMajor : Summable (fun z : L =>
      Real.exp (a*‖x‖^2) * Real.exp (-(a/2)*‖(z:V)‖^2)) := by
    simpa only [Submodule.norm_coe] using
      hBase.mul_left (Real.exp (a*‖x‖^2))
  apply hMajor.of_nonneg_of_le
    (fun z => (Real.exp_pos _).le)
  intro z
  exact translated_gaussian_le_unshifted
    a ha (z:V) x


/-- The original paper's "finite index does not matter" ANALYTIC
claim, with the finite collection of shifted lattices made explicit.
No disjointness assumption is needed to prove summability on their
disjoint sigma index; a true union/counting identification on the
original arithmetic divisor class group remains geometric. -/
theorem class_gaussian_summable_on_finitely_many_cosets
    {ι : Type*} [Fintype ι]
    (shifts : ι → V) (a : ℝ) (ha : 0 < a) :
    Summable (fun p : Σ _i : ι, L =>
      Real.exp (-a*‖(p.2 : V)-shifts p.1‖^2)) := by
  apply (summable_sigma_of_nonneg
    (fun p : Σ _i : ι, L => (Real.exp_pos _).le)).2
  constructor
  · intro i
    exact class_gaussian_summable_on_lattice_translate
      L a ha (shifts i)
  · exact Summable.of_finite

end ArithCoh.Faltings.Calculus
