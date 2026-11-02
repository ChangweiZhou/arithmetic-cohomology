module

public import RequestProject.Faltings.Calculus.ArakelovPrincipalProductFormula
public import Mathlib.NumberTheory.NumberField.FractionalIdeal
public import Mathlib.RingTheory.FractionalIdeal.Norm

/-!
# Faltings 1984 §2: degree of an actual rank-one fractional O_K-lattice

This is the arithmetic-base line construction used when a section
`s : Spec O_K -> X` pulls back a line `O_X(D)`.  Instead of an abstract
rank-one module with a supplied degree, we use an *actual nonzero fractional
ideal* of `O_K`, and the independently defined fractional-ideal absolute
norm.  A log metric coefficient at each actual infinite place specifies the
positive Hermitian scale of the embedding of this lattice into `K`.

The degree uses the fixed Faltings sign:
  deg(I,h) = -log N(I) - Σ_{v|∞} mult(v) log h_v.

For the principal lattice `x O_K` with the metric transported from the
standard unit lattice, the generator `x` has norm one at every infinite
place; hence `h_v = 1/|x|_v`. The proof derives degree zero using the
true fractional-ideal norm theorem and the actual number-field infinite
place product formula (not an assumed principal-divisor relation).

Extension from this fractional-ideal chart to the *actual* pullback sheaf,
independence of its chosen generic frame, and the arithmetic-surface
intersection pairing remain open.
-/

@[expose] public noncomputable section
open NumberField
set_option autoImplicit false
open scoped Finset nonZeroDivisors

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- A concrete rank-one lattice in the actual number field, with its
finite norm and logarithmic coefficients at the actual infinite places.
The real logarithms parameterize positive scales via the exponential. -/
structure MetrizedFractionalLine (K : Type*) [Field K] [NumberField K] where
  lattice : FractionalIdeal (𝓞 K)⁰ K
  lattice_ne_zero : lattice ≠ 0
  logScale : NumberField.InfinitePlace K → ℝ

/-- The genuine base arithmetic degree, not an abstract formal degree map.
Its finite part is Mathlib's fractional-ideal norm. -/
noncomputable def MetrizedFractionalLine.arakelovDegree (I : MetrizedFractionalLine K) : ℝ :=
  -Real.log ((FractionalIdeal.absNorm I.lattice : ℚ) : ℝ) -
    ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * I.logScale v

/-- A principal fractional lattice, with the metric transported by the
actual multiplication map `y ↦ x*y`. The canonical generator `x` has
norm exactly 1 at all infinite places. -/
noncomputable def principalMetrizedFractionalLine (x : K) (hx : x ≠ 0) :
    MetrizedFractionalLine K where
  lattice := FractionalIdeal.spanSingleton (𝓞 K)⁰ x
  lattice_ne_zero := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx
  logScale v := -Real.log (v x)

/-- The source's archimedean multiplicities really give the norm of `x`.
No arbitrary epsilon weights are introduced. -/
theorem infinitePlaceLogNorm_sum (x : K) (hx : x ≠ 0) :
    (∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) * Real.log (v x)) =
      Real.log (|(Algebra.norm ℚ x : ℚ)| : ℝ) := by
  have hv : ∀ v : NumberField.InfinitePlace K, v x ≠ 0 :=
    fun v => (NumberField.InfinitePlace.pos_iff.mpr hx).ne'
  have h := congrArg Real.log (NumberField.InfinitePlace.prod_eq_abs_norm x)
  simpa only [Real.log_prod (fun v _ => pow_ne_zero _ (hv v)), Real.log_pow, Rat.cast_abs] using h

/-- Actual principal degree vanishing for the base of the arithmetic
surface, from independent norm and place formulas. -/
theorem principalMetrizedFractionalLine_degree_zero (x : K) (hx : x ≠ 0) :
    (principalMetrizedFractionalLine x hx).arakelovDegree = 0 := by
  have hn :
      ((FractionalIdeal.absNorm
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ x) : ℚ) : ℝ) =
        (|(Algebra.norm ℚ x : ℚ)| : ℝ) := by
    rw [FractionalIdeal.absNorm_span_singleton (𝓞 K) x]
    simp
  unfold MetrizedFractionalLine.arakelovDegree principalMetrizedFractionalLine
  rw [hn]
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [← infinitePlaceLogNorm_sum x hx]
  ring


/-- Transport an *actual fractional ideal* and its archimedean metric by
multiplication by a nonzero element of K.  A section represented by `z`
before transport is represented by `x*z` afterward; the metric is corrected
by the exact absolute value at each genuine infinite place. -/
noncomputable def MetrizedFractionalLine.transport (I : MetrizedFractionalLine K)
    (x : K) (hx : x ≠ 0) : MetrizedFractionalLine K where
  lattice := FractionalIdeal.spanSingleton (𝓞 K)⁰ x * I.lattice
  lattice_ne_zero := mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hx)
    I.lattice_ne_zero
  logScale v := I.logScale v - Real.log (v x)

/-- Isometric change of rational trivialization preserves the *concrete*
arithmetic degree. The proof depends on the multiplicativity of the actual
fractional-ideal norm and the real/complex-weighted infinite place formula.
It does not assume the sought degree invariance as a structure field. -/
theorem MetrizedFractionalLine.transport_degree (I : MetrizedFractionalLine K)
    (x : K) (hx : x ≠ 0) :
    (I.transport x hx).arakelovDegree = I.arakelovDegree := by
  have hI : FractionalIdeal.absNorm I.lattice ≠ (0 : ℚ) :=
    (FractionalIdeal.absNorm_eq_zero_iff).not.mpr I.lattice_ne_zero
  have hIR : ((FractionalIdeal.absNorm I.lattice : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast hI
  have hN : (Algebra.norm ℚ x : ℚ) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr hx
  have hNR : (|(Algebra.norm ℚ x : ℚ)| : ℝ) ≠ 0 := by
    exact_mod_cast (abs_ne_zero.mpr hN)
  have hnorm :
      ((FractionalIdeal.absNorm
          (FractionalIdeal.spanSingleton (𝓞 K)⁰ x * I.lattice) : ℚ) : ℝ) =
      (|(Algebra.norm ℚ x : ℚ)| : ℝ) *
        ((FractionalIdeal.absNorm I.lattice : ℚ) : ℝ) := by
    rw [map_mul, FractionalIdeal.absNorm_span_singleton (𝓞 K) x]
    push_cast
    ring
  unfold MetrizedFractionalLine.arakelovDegree MetrizedFractionalLine.transport
  dsimp only
  rw [hnorm, Real.log_mul hNR hIR]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← infinitePlaceLogNorm_sum x hx]
  ring

end ArithCoh.Faltings.Calculus

