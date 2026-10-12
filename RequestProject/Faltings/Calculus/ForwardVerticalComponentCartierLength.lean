import RequestProject.Faltings.Calculus.FiniteCartierIntersectionAdditivity
import Mathlib.Algebra.Regular.Pow
import Mathlib.Algebra.Regular.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Faltings 1984 §2: break a genuine vertical Cartier fibre into local components

The previous forward sweep computed the arithmetic intersection with
the WHOLE scheme-theoretic fibre X_v. On a regular arithmetic surface,
the local equation of this fibre at x is a uniformizer π in O_(X,x).
Its Weil divisor has a local factorization

    π = u * ∏_{i∈s} t_i ^ m_i,

where u is a LOCAL UNIT, the t_i cut out the actual vertical
irreducible components passing through x, and m_i are their
geometric multiplicities. This factorization is the next
REGULAR-SURFACE/UFD geometric task, and is not silently asserted
for every projective-flat surface.

This file completes the algebraic implication from such a
factorization. Let e cut out a horizontal Cartier divisor at x.
Crucially π is NONZERODIVISOR modulo e by horizontal flatness.
Then every component factor t_i that occurs with positive
multiplicity is also a nonzerodivisor modulo e, because it
divides π. Thus the ALREADY PROVED short exact Cartier
restriction sequence can be iterated without assuming
regularity of each component as an independent hypothesis.

Result, as an exact ℕ∞ module-length equation:

  length_A A/(e,π) = ∑_{i∈s} m_i * length_A A/(e,t_i).

No use of ENat.toNat, and no hLength or desired intersection
value is a hypothesis. Bad-reduction multiplicities and
nonreduced fibres are retained.

Source-only WIP: no Lean compilation/kernel audit was run.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {A : Type*} [CommRing A]

/-- The pair (e,1) cuts out the EMPTY intersection, so its
actual Cartier intersection length vanishes. -/
theorem finiteCartierIntersectionLength_one_right (e : A) :
    finiteCartierIntersectionLength A e 1 = 0 := by
  apply (finiteCartierIntersectionLength_eq_zero_iff A e 1).mpr
  apply Ideal.eq_top_iff_one.mpr
  change (1 : A) ∈ Ideal.span ({e, 1} : Set A)
  exact Ideal.subset_span (by simp)

/-- A product of genuine local Cartier equations can be split
into the sum of their actual quotient MODULE LENGTHS when
the factors are nonzerodivisors on the fixed horizontal
Cartier quotient A/(e). This is an induction on the existing
Faltings exact-sequence additivity theorem. -/
theorem finiteCartierIntersectionLength_prod_right
    {ι : Type*} (e : A) (t : ι → A) (s : Finset ι)
    (hReg : ∀ i ∈ s,
      IsRegular (Ideal.Quotient.mk (firstIdeal A e) (t i))) :
    finiteCartierIntersectionLength A e (∏ i ∈ s, t i) =
      ∑ i ∈ s, finiteCartierIntersectionLength A e (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.prod_empty, Finset.sum_empty] using
        finiteCartierIntersectionLength_one_right (A := A) e
  | @insert i s hi ih =>
      have hRegS : ∀ j ∈ s,
          IsRegular (Ideal.Quotient.mk (firstIdeal A e) (t j)) :=
        fun j hj => hReg j (Finset.mem_insert_of_mem hj)
      have hRegI :
          IsRegular (Ideal.Quotient.mk (firstIdeal A e) (t i)) :=
        hReg i (Finset.mem_insert_self i s)
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      calc
        finiteCartierIntersectionLength A e (t i * ∏ j ∈ s, t j) =
            finiteCartierIntersectionLength A e
              ((∏ j ∈ s, t j) * t i) := by rw [mul_comm]
        _ = finiteCartierIntersectionLength A e (∏ j ∈ s, t j) +
              finiteCartierIntersectionLength A e (t i) :=
            finiteCartierIntersectionLength_mul_right A e
              (∏ j ∈ s, t j) (t i) hRegI
        _ = finiteCartierIntersectionLength A e (t i) +
              ∑ j ∈ s, finiteCartierIntersectionLength A e (t j) := by
          rw [ih hRegS]
          exact add_comm _ _

/-- An actual vertical Cartier component with local equation t
and geometric multiplicity m contributes m times the local
intersection length. All additivity is from the previously proved
Cartier short exact restriction sequence, not numeric bilinearity
assumed of a pairing. -/
theorem finiteCartierIntersectionLength_pow_right
    (e t : A)
    (hReg : IsRegular (Ideal.Quotient.mk (firstIdeal A e) t))
    (m : ℕ) :
    finiteCartierIntersectionLength A e (t ^ m) =
      (m : ℕ∞) * finiteCartierIntersectionLength A e t := by
  induction m with
  | zero =>
      simpa only [pow_zero, Nat.cast_zero, zero_mul] using
        finiteCartierIntersectionLength_one_right (A := A) e
  | succ m ih =>
      rw [pow_succ,
        finiteCartierIntersectionLength_mul_right A e (t ^ m) t hReg,
        ih]
      simp only [Nat.cast_succ, add_mul, one_mul, add_comm]

/-- If a finite product is nonzerodivisor, so is EVERY factor.
This works also for factors which are units. In particular,
when π is regular on a flat horizontal quotient, no new
component-regularity condition is needed for the local
vertical Weil decomposition. -/
theorem finiteCartier_isRegular_of_prod_factor
    {B : Type*} [CommRing B]
    {ι : Type*} (s : Finset ι) (f : ι → B)
    (h : IsRegular (∏ j ∈ s, f j))
    (i : ι) (hi : i ∈ s) :
    IsRegular (f i) := by
  classical
  have hf : (∏ j ∈ s, f j) = f i * ∏ j ∈ s.erase i, f j := by
    conv_lhs =>
      rw [← Finset.insert_erase hi,
        Finset.prod_insert (Finset.not_mem_erase i s)]
  rw [hf] at h
  exact IsRegular.of_mul_left h

/-- The exact local WEIL-MULTIPLICITY formula for the original
horizontal/vertical Cartier intersection on a regular model.

π is the actual base-uniformizer equation; t_i are local
equations for components of the original vertical fibre;
m_i are their geometric multiplicities. The only
geometric assumptions are the explicit UFD-style local
factorization and horizontal flatness (π regular modulo e).

No component regularity, finite intersection lengths, pairing,
Green normalization or RR conclusion is passed as an input. -/
theorem finiteCartierIntersectionLength_verticalComponentSum
    {ι : Type*} (e π : A)
    (s : Finset ι) (t : ι → A) (m : ι → ℕ)
    (u : Aˣ)
    (hπ : π = (u : A) * ∏ i ∈ s, t i ^ m i)
    (hπRegular :
      IsRegular (Ideal.Quotient.mk (firstIdeal A e) π)) :
    finiteCartierIntersectionLength A e π =
      ∑ i ∈ s,
        (m i : ℕ∞) * finiteCartierIntersectionLength A e (t i) := by
  classical
  let ρ : A →+* (A ⧸ firstIdeal A e) := Ideal.Quotient.mk _
  have hπ' :
      ρ π = ρ (u : A) * ∏ i ∈ s, (ρ (t i)) ^ m i := by
    simpa only [map_mul, map_prod, map_pow] using congrArg ρ hπ
  have hRegProduct :
      IsRegular (∏ i ∈ s, (ρ (t i)) ^ m i) := by
    change IsRegular (ρ π) at hπRegular
    rw [hπ'] at hπRegular
    exact IsRegular.of_mul_right hπRegular
  have hRegPow (i : ι) (hi : i ∈ s) :
      IsRegular ((ρ (t i)) ^ m i) :=
    finiteCartier_isRegular_of_prod_factor s
      (fun j => (ρ (t j)) ^ m j) hRegProduct i hi
  have hRegT (i : ι) (hi : i ∈ s) (hm : 0 < m i) :
      IsRegular (ρ (t i)) :=
    (IsRegular.pow_iff hm).mp (hRegPow i hi)
  have hRegFactors : ∀ i ∈ s,
      IsRegular (Ideal.Quotient.mk (firstIdeal A e) (t i ^ m i)) := by
    intro i hi
    simpa only [map_pow] using hRegPow i hi
  calc
    finiteCartierIntersectionLength A e π =
        finiteCartierIntersectionLength A e
          ((u : A) * ∏ i ∈ s, t i ^ m i) := by rw [hπ]
    _ = finiteCartierIntersectionLength A e (∏ i ∈ s, t i ^ m i) :=
      finiteCartierIntersectionLength_unit_right A u e _
    _ = ∑ i ∈ s,
          finiteCartierIntersectionLength A e (t i ^ m i) :=
      finiteCartierIntersectionLength_prod_right e
        (fun i => t i ^ m i) s hRegFactors
    _ = ∑ i ∈ s,
          (m i : ℕ∞) * finiteCartierIntersectionLength A e (t i) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hm : m i = 0
      · simp only [hm, pow_zero, Nat.cast_zero, zero_mul]
        exact finiteCartierIntersectionLength_one_right (A := A) e
      · exact finiteCartierIntersectionLength_pow_right e (t i)
          (hRegT i hi (Nat.pos_of_ne_zero hm)) (m i)

end ArithCoh.Faltings.Calculus
