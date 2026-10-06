module

public import RequestProject.ProjectiveTwists.CoordinateRatios

/-!
# Coordinate generation in every standard projective chart

The actual homogeneous fractions `X_j / X_i` generate the degree-zero
homogeneous localization of `R[X_0, ..., X_N]` away from `X_i`, over the
degree-zero coefficient ring. This uses the total-degree grading of the
existing projective space, for every `N` and every commutative ring `R`.

The key identity identifies a homogeneous monomial fraction with a product
of these actual coordinate fractions. The homogeneous-localization span
theorem then proves generation. No domain or nontriviality assumption is
needed.

This is an algebraic chart-ring statement. It does not yet transport the
generators through complex base change or a closed immersion, and it makes
no analytic compactness assertion.
-/

@[expose] public section

noncomputable section

open MvPolynomial HomogeneousLocalization
open scoped BigOperators

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The existing coordinate fraction has its literal value in the ordinary localization. -/
theorem coordinateFraction_val (i j : Fin (N + 1)) :
    (coordinateFraction R N i j).val =
      Localization.mk (X j)
        (⟨X i ^ 1, ⟨1, rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) R)) :=
  rfl

/-- A coordinate monomial is homogeneous of the sum of its exponents. -/
theorem coordinateMonomial_mem (a : Fin (N + 1) → ℕ) :
    (∏ j, (X j : MvPolynomial (Fin (N + 1)) R) ^ a j) ∈
      grading R N (∑ j, a j) := by
  simpa only [smul_eq_mul, mul_one] using
    SetLike.prod_pow_mem_graded (grading R N) (F := Finset.univ)
      (fun _ : Fin (N + 1) => (1 : ℕ))
      (fun j => (X j : MvPolynomial (Fin (N + 1)) R)) a
      (fun j _ => coordinate_mem R N j)

/-- Products of coordinate fractions have the expected common power of `X_i` as denominator. -/
theorem coordinateFraction_prod_pow_val (i : Fin (N + 1)) (a : Fin (N + 1) → ℕ) :
    (∏ j, coordinateFraction R N i j ^ a j).val =
      Localization.mk (∏ j, (X j : MvPolynomial (Fin (N + 1)) R) ^ a j)
        (⟨X i ^ (∑ j, a j), ⟨∑ j, a j, rfl⟩⟩ :
          Submonoid.powers (X i : MvPolynomial (Fin (N + 1)) R)) := by
  change algebraMap (Away (grading R N) (X i))
    (Localization.Away (X i : MvPolynomial (Fin (N + 1)) R))
    (∏ j, coordinateFraction R N i j ^ a j) = _
  simp only [map_prod, map_pow, HomogeneousLocalization.algebraMap_apply,
    coordinateFraction_val, Localization.mk_pow, Localization.mk_prod]
  congr 1
  apply Subtype.ext
  simp only [SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow, pow_one,
    Finset.prod_pow_eq_pow_sum]

/-- Every degree-balanced coordinate monomial fraction is a product of coordinate fractions. -/
theorem coordinateMonomialFraction_eq_prod (i : Fin (N + 1)) (m : ℕ)
    (a : Fin (N + 1) → ℕ) (ha : ∑ j, a j = m) :
    Away.mk (grading R N) (coordinate_mem R N i) m
      (∏ j, (X j : MvPolynomial (Fin (N + 1)) R) ^ a j)
      (by simpa only [smul_eq_mul, mul_one, ha] using coordinateMonomial_mem R N a) =
        ∏ j, coordinateFraction R N i j ^ a j := by
  apply HomogeneousLocalization.val_injective
  rw [Away.val_mk, coordinateFraction_prod_pow_val, ha]

/-- The actual standard-chart coordinate fractions generate its entire homogeneous localization. -/
theorem coordinateFraction_adjoin_top (i : Fin (N + 1)) :
    Algebra.adjoin (grading R N 0) (Set.range (coordinateFraction R N i)) = ⊤ := by
  apply top_unique
  change (⊤ : Submodule (grading R N 0) (Away (grading R N) (X i))) ≤
    (Algebra.adjoin (grading R N 0) (Set.range (coordinateFraction R N i))).toSubmodule
  rw [← Away.span_mk_prod_pow_eq_top (coordinate_mem R N i)
    (fun j : Fin (N + 1) => (X j : MvPolynomial (Fin (N + 1)) R))
    (coordinates_adjoin_top R N) (fun _ => (1 : ℕ)) (coordinate_mem R N),
    Submodule.span_le]
  rintro _ ⟨m, a, ha, rfl⟩
  rw [coordinateMonomialFraction_eq_prod R N i m a
    (by simpa only [smul_eq_mul, mul_one] using ha)]
  apply Subalgebra.prod_mem
  intro j _
  have hj : coordinateFraction R N i j ∈
      Algebra.adjoin (grading R N 0) (Set.range (coordinateFraction R N i)) :=
    Algebra.subset_adjoin ⟨j, rfl⟩
  exact Subalgebra.pow_mem _ hj _

end ArithCoh.Projective
