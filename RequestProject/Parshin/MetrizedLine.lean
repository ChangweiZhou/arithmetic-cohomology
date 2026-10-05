module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Arithmetic degree of a metrized fractional line

This is a concrete arithmetic foundation: a rank-one lattice in `K` is a
nonzero fractional ideal of its ring of integers. A metric at an infinite
place is specified by the log norm of the generic basis `1`. The multiplicity
of a complex place is two, exactly matching the papers' convention of counting
both complex embeddings. We prove independence of the rational section by
Mathlib's proved number-field product formula, rather than assume an
arithmetic-degree identity.

This file does not identify a line with the Hodge determinant of a curve and
does not assert numerical arithmetic Noether.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped BigOperators nonZeroDivisors
open NumberField

namespace ArithCoh.Parshin

variable (K : Type*) [Field K] [NumberField K]

structure MetrizedFractionalLine where
  lattice : FractionalIdeal (𝓞 K)⁰ K
  lattice_ne_zero : lattice ≠ 0
  logMetric : InfinitePlace K → ℝ

variable {K}

theorem log_norm_eq_infinite_sum {c : K} (hc : c ≠ 0) :
    Real.log (|Algebra.norm ℚ c| : ℚ) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w c) := by
  rw [← InfinitePlace.prod_eq_abs_norm, Real.log_prod]
  · simp_rw [Real.log_pow]
  · intro w _
    exact pow_ne_zero _ ((map_ne_zero _).mpr hc)

/-- Finite index and infinite norm of an actual principal integral map agree.
The finite side is the cardinality of its quotient, not an assumed index. -/
theorem principal_quotient_log {a : 𝓞 K} (ha : a ≠ 0) :
    Real.log (Nat.card (𝓞 K ⧸ Ideal.span {a})) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w (a : K)) := by
  have hac : (a : K) ≠ 0 := by exact_mod_cast ha
  have hcard : (Nat.card (𝓞 K ⧸ Ideal.span {a}) : ℝ) =
      (|(Algebra.norm ℚ (a : K))| : ℚ) := by
    have h : (Ideal.absNorm (Ideal.span {a}) : ℝ) =
        (|(Algebra.norm ℚ (a : K))| : ℚ) := by
      rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs]
      rw [Int.cast_abs, Rat.cast_abs]
      have hn := Algebra.coe_norm_int (x := a)
      exact congrArg abs (by exact_mod_cast hn)
    simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h
  rw [hcard]
  exact log_norm_eq_infinite_sum hac

namespace MetrizedFractionalLine

def degree (L : MetrizedFractionalLine K) : ℝ :=
  -Real.log (FractionalIdeal.absNorm L.lattice : ℝ)
    - ∑ w : InfinitePlace K, (w.mult : ℝ) * L.logMetric w

def finiteSectionDegree (L : MetrizedFractionalLine K) (c : K) : ℝ :=
  Real.log (|Algebra.norm ℚ c| : ℚ) - Real.log (FractionalIdeal.absNorm L.lattice : ℝ)

def infiniteSectionLogNorm (L : MetrizedFractionalLine K) (c : K) : ℝ :=
  ∑ w : InfinitePlace K, (w.mult : ℝ) * (Real.log (w c) + L.logMetric w)

/-- The section formula for arithmetic degree, derived from the product
formula for the actual nonzero number-field element `c`. -/
theorem degree_eq_section (L : MetrizedFractionalLine K) {c : K} (hc : c ≠ 0) :
    L.degree = L.finiteSectionDegree c - L.infiniteSectionLogNorm c := by
  unfold degree finiteSectionDegree infiniteSectionLogNorm
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [log_norm_eq_infinite_sum hc]
  ring

theorem section_independent (L : MetrizedFractionalLine K) {c c' : K}
    (hc : c ≠ 0) (hc' : c' ≠ 0) :
    L.finiteSectionDegree c - L.infiniteSectionLogNorm c =
      L.finiteSectionDegree c' - L.infiniteSectionLogNorm c' := by
  rw [← L.degree_eq_section hc, ← L.degree_eq_section hc']

def tensor (L M : MetrizedFractionalLine K) : MetrizedFractionalLine K where
  lattice := L.lattice * M.lattice
  lattice_ne_zero := mul_ne_zero L.lattice_ne_zero M.lattice_ne_zero
  logMetric w := L.logMetric w + M.logMetric w

theorem norm_pos (L : MetrizedFractionalLine K) :
    0 < (FractionalIdeal.absNorm L.lattice : ℝ) := by
  have hn : 0 < FractionalIdeal.absNorm L.lattice :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr L.lattice_ne_zero))
  exact_mod_cast hn

theorem tensor_degree (L M : MetrizedFractionalLine K) :
    (L.tensor M).degree = L.degree + M.degree := by
  unfold degree tensor
  rw [map_mul, Rat.cast_mul, Real.log_mul (ne_of_gt L.norm_pos) (ne_of_gt M.norm_pos)]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- Change of generic basis by `c`: the coordinate lattice is divided by `c`
and the metric of the new basis is multiplied by its absolute value. -/
def coordinateLine (c : K) (hc : c ≠ 0) : MetrizedFractionalLine K where
  lattice := FractionalIdeal.spanSingleton (𝓞 K)⁰ c⁻¹
  lattice_ne_zero := FractionalIdeal.spanSingleton_ne_zero_iff.mpr (inv_ne_zero hc)
  logMetric w := Real.log (w c)

theorem coordinateLine_degree (c : K) (hc : c ≠ 0) :
    (coordinateLine c hc).degree = 0 := by
  unfold degree coordinateLine
  rw [FractionalIdeal.absNorm_span_singleton]
  simp only [Algebra.norm_inv, abs_inv, Rat.cast_inv, Real.log_inv, neg_neg]
  rw [log_norm_eq_infinite_sum hc]
  exact sub_self _

def reframe (L : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0) :
    MetrizedFractionalLine K := L.tensor (coordinateLine c hc)

/-- Arithmetic degree is invariant under a genuine coordinate change of the
lattice and metric together. -/
theorem reframe_degree (L : MetrizedFractionalLine K) (c : K) (hc : c ≠ 0) :
    (L.reframe c hc).degree = L.degree := by
  rw [reframe, tensor_degree, coordinateLine_degree, add_zero]

end MetrizedFractionalLine
end ArithCoh.Parshin
