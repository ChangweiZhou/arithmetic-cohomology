module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Faltings 1984, §2 — principal arithmetic degree on Spec(O_K)

This is the actual number-field product formula in the real logarithmic
normalization used for principal Arakelov divisors (pp. 391–392).  The
archimedean multiplicities are `InfinitePlace.mult`, i.e. one for real
places and two for complex places; the finite norm is Mathlib's normalized
adelic absolute value and therefore already includes the residue-field
cardinality.  No independent weights or formal principal relation are
postulated.

This is NOT yet the geometric assertion `(div f, D) = 0` on an arithmetic
surface: extending the equation from the arithmetic base to the genuine
pullback of the line O(D) along a section, and the all-divisor
intersection/presentation-independence theorem, remain to be proved.
-/

@[expose] public noncomputable section

open scoped Finset

namespace ArithCoh.Faltings.Calculus

variable {K : Type*} [Field K] [NumberField K]

/-- The actual archimedean part of the global scalar product formula,
including the fixed real/complex multiplicity. -/
noncomputable def principalArchimedeanMass (x : K) : ℝ :=
  ∏ w : NumberField.InfinitePlace K, w x ^ w.mult

/-- The finite part is a finite product because `x ≠ 0` has only finitely
many nontrivial normalized valuations. We retain Mathlib's `finprod`
which is totalized at zero. -/
noncomputable def principalFiniteMass (x : K) : ℝ :=
  ∏ᶠ w : NumberField.FinitePlace K, w x

/-- The product formula for the actual places of K, not a free formal place
index. This is the multiplicative version of vanishing principal degree. -/
theorem principalMass_mul_eq_one {x : K} (hx : x ≠ 0) :
    principalArchimedeanMass x * principalFiniteMass x = 1 := by
  exact NumberField.prod_abs_eq_one hx

/-- The actual logarithmic principal degree of the base field.  Both finite
and infinite contributions are kept separately for later comparison with
local Cartier lengths and metrized pullback lines. -/
noncomputable def principalLogDegree (x : K) : ℝ :=
  Real.log (principalArchimedeanMass x) + Real.log (principalFiniteMass x)

/-- The arithmetic degree of the principal datum is *proved* zero from the
number-field product formula, with real/complex weights built into the
original place types. No principal-vanishing axiom is assumed. -/
theorem principalLogDegree_eq_zero {x : K} (hx : x ≠ 0) :
    principalLogDegree x = 0 := by
  have hprod := principalMass_mul_eq_one (K := K) hx
  have hne : principalArchimedeanMass x * principalFiniteMass x ≠ 0 := by
    rw [hprod]
    exact one_ne_zero
  obtain ⟨ha, hf⟩ := mul_ne_zero_iff.mp hne
  unfold principalLogDegree
  rw [← Real.log_mul ha hf, hprod, Real.log_one]

end ArithCoh.Faltings.Calculus
