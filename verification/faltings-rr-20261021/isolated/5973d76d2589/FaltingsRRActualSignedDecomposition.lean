import RequestProject.Round4E.ProjectiveCurve
import RequestProject.Faltings.Calculus.FormalArakelovDivisor
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Finsupp.SMulWithZero

/-!
PRIVATE ACTUAL RR APPLICATION, SOURCE ONLY / UNCOMPILED.

The finite indices are the actual codimension-one points of C.X. A finite
prime is horizontal precisely when its image in Spec(O_K) is the zero
prime, that is, the generic point. The vertical predicate is the complement.
Both predicates include the positive and negative single-prime operations.
The infinite operations have arbitrary real coefficients, one actual
InfinitePlace K at a time. No decomposition/classification axiom is assumed.

This file supplies only the final induction's signed-list argument. It
does not identify O(D), the determinant norms, chi, omega, the intersection
pairing, or any of the three local increment arguments. In particular,
this is not an arithmetic RR theorem and is not for publication separately.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Faltings.Calculus
open scoped BigOperators Classical

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev actualRRPrime :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

private abbrev actualRRDivisor :=
  FormalArakelovDivisor (actualRRPrime C) (InfinitePlace K)

/-- The zero prime of O_K is its actual generic point. -/
private def actualRRHorizontal (d : actualRRDivisor C) : Prop :=
  ∃ p : actualRRPrime C, (C.f p.1).asIdeal = ⊥ ∧
    (d = finitePrime (actualRRPrime C) (InfinitePlace K) p ∨
     d = -finitePrime (actualRRPrime C) (InfinitePlace K) p)

private def actualRRVertical (d : actualRRDivisor C) : Prop :=
  ∃ p : actualRRPrime C, (C.f p.1).asIdeal ≠ ⊥ ∧
    (d = finitePrime (actualRRPrime C) (InfinitePlace K) p ∨
     d = -finitePrime (actualRRPrime C) (InfinitePlace K) p)

private def actualRRInfinite (d : actualRRDivisor C) : Prop :=
  ∃ (v : InfinitePlace K) (t : ℝ),
    d = infiniteFibre (actualRRPrime C) (InfinitePlace K) v t

private theorem actualRR_signed_prime_allowed
    (p : actualRRPrime C) (d : actualRRDivisor C)
    (hd : d = finitePrime (actualRRPrime C) (InfinitePlace K) p ∨
      d = -finitePrime (actualRRPrime C) (InfinitePlace K) p) :
    actualRRHorizontal C d ∨ actualRRVertical C d ∨ actualRRInfinite C d := by
  classical
  by_cases hp : (C.f p.1).asIdeal = ⊥
  · exact Or.inl ⟨p, hp, hd⟩
  · exact Or.inr (Or.inl ⟨p, hp, hd⟩)

/-- An integer multiplicity is literally a repeated signed prime list. -/
private theorem actualRR_single_signed_list (p : actualRRPrime C) (z : ℤ) :
    ∃ xs : List (actualRRDivisor C),
      (∀ c ∈ xs, actualRRHorizontal C c ∨ actualRRVertical C c ∨
        actualRRInfinite C c) ∧
      xs.sum = includeFinite (actualRRPrime C) (InfinitePlace K) (Finsupp.single p z) := by
  classical
  cases z with
  | ofNat n =>
      refine ⟨List.replicate n (finitePrime (actualRRPrime C) (InfinitePlace K) p),
        ?_, ?_⟩
      · intro c hc
        exact actualRR_signed_prime_allowed C p c
          (Or.inl (List.eq_of_mem_replicate hc))
      · simp [List.sum_replicate, finitePrime, includeFinite, nsmul_eq_mul]
  | negSucc n =>
      refine ⟨List.replicate (n + 1)
        (-finitePrime (actualRRPrime C) (InfinitePlace K) p), ?_, ?_⟩
      · intro c hc
        exact actualRR_signed_prime_allowed C p c
          (Or.inr (List.eq_of_mem_replicate hc))
      · simp [List.sum_replicate, finitePrime, includeFinite,
          nsmul_neg, nsmul_eq_mul, ← Finsupp.single_neg, Int.negSucc_eq]

private theorem actualRR_finite_signed_list (d : actualRRPrime C →₀ ℤ) :
    ∃ xs : List (actualRRDivisor C),
      (∀ c ∈ xs, actualRRHorizontal C c ∨ actualRRVertical C c ∨
        actualRRInfinite C c) ∧
      xs.sum = includeFinite (actualRRPrime C) (InfinitePlace K) d := by
  classical
  induction d using Finsupp.induction with
  | zero =>
      exact ⟨[], by simp, rfl⟩
  | single_add p z d _hp _hz ih =>
      obtain ⟨xs, hxs, hsumx⟩ := actualRR_single_signed_list C p z
      obtain ⟨ys, hys, hsumy⟩ := ih
      refine ⟨xs ++ ys, ?_, ?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hxs c hc
        · exact hys c hc
      · rw [List.sum_append, hsumx, hsumy]
        simp [includeFinite]

private theorem actualRR_infinite_list (r : InfinitePlace K → ℝ) :
    ∃ xs : List (actualRRDivisor C),
      (∀ c ∈ xs, actualRRHorizontal C c ∨ actualRRVertical C c ∨
        actualRRInfinite C c) ∧
      xs.sum = includeInfinite (actualRRPrime C) (InfinitePlace K) r := by
  classical
  refine ⟨(Finset.univ : Finset (InfinitePlace K)).toList.map
    (fun v => infiniteFibre (actualRRPrime C) (InfinitePlace K) v (r v)), ?_, ?_⟩
  · intro c hc
    obtain ⟨v, _hv, hvc⟩ := List.mem_map.mp hc
    exact Or.inr (Or.inr ⟨v, r v, hvc.symm⟩)
  · rw [Finset.sum_map_toList]
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp [infiniteFibre, includeInfinite]
    · rw [Prod.snd_sum]
      funext v
      simp [Finset.sum_apply, infiniteFibre, includeInfinite]

/-- Exact hDecompose argument, on the actual integral/real divisor carrier.
No RR increment, geometry-to-line identification, or metric identity is
concluded by this private application. -/
private theorem actualRR_hDecompose (D : actualRRDivisor C) :
    ∃ xs : List (actualRRDivisor C),
      (∀ c ∈ xs, actualRRHorizontal C c ∨ actualRRVertical C c ∨
        actualRRInfinite C c) ∧ xs.sum = D := by
  obtain ⟨xs, hxs, hsumx⟩ := actualRR_finite_signed_list C D.1
  obtain ⟨ys, hys, hsumy⟩ := actualRR_infinite_list C D.2
  refine ⟨xs ++ ys, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hxs c hc
    · exact hys c hc
  · rw [List.sum_append, hsumx, hsumy]
    exact formalArakelov_decompose (actualRRPrime C) (InfinitePlace K) D

#print axioms actualRR_hDecompose
#check actualRR_hDecompose

end ArithCoh.Faltings.RiemannRochConstruction
