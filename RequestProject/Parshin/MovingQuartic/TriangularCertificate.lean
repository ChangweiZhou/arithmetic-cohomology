import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Triangular evaluation certificates

An arbitrary bivariate polynomial of total degree at most `n` is determined
by evaluations at `i+j ≤ n`, for any two injective lists of abscissae.
The coefficient bound is the ordinary total-degree support condition in
`K[Y][X]`, not a hypothesis that evaluation is injective.

This theorem supplies the uniqueness step in a resultant certificate. It
does not supply the actual resultant, its degree bound, or its evaluations.
-/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MovingQuartic
open Polynomial
variable {K : Type*} [CommRing K] [IsDomain K]

/-- Total degree at most `n`, in the nested polynomial representation. -/
def TriangularDegree (p : Polynomial (Polynomial K)) (n : ℕ) : Prop :=
  ∀ i j : ℕ, n < i+j → (p.coeff i).coeff j = 0

def row (p : Polynomial (Polynomial K)) (y : K) : Polynomial K :=
  p.map (evalRingHom y)

theorem coefficient_degree {p : Polynomial (Polynomial K)} {n i : ℕ}
    (h : TriangularDegree p n) : (p.coeff i).natDegree ≤ n-i := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  exact h i j (by omega)

theorem coefficient_zero_above {p : Polynomial (Polynomial K)} {n i : ℕ}
    (h : TriangularDegree p n) (hi : n < i) : p.coeff i = 0 := by
  ext j
  exact h i j (by omega)

theorem triangular_zero (p : Polynomial (Polynomial K)) (n : ℕ)
    (x y : ℕ → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hdegree : TriangularDegree p n)
    (hgrid : ∀ i j : ℕ, i+j ≤ n → (row p (y j)).eval (x i) = 0) : p = 0 := by
  have hrows : ∀ j : ℕ, j ≤ n → row p (y j) = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hrow_degree : (row p (y j)).natDegree ≤ n-j := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        have hcoeff : p.coeff i = 0 := by
          by_cases hin : n < i
          · exact coefficient_zero_above hdegree hin
          · apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p.coeff i)
                (f := fun t : Fin j => y t.val)
            · intro a b hab
              exact Fin.ext (hy hab)
            · intro t
              have ht := congrArg (fun q : Polynomial K => q.coeff i)
                (ih t.val t.isLt (by omega))
              simpa only [row, coeff_map, coe_evalRingHom, coeff_zero] using ht
            · simpa only [Fintype.card_fin] using
                lt_of_le_of_lt (coefficient_degree hdegree) (by omega : n-i < j)
        simp only [row, coeff_map, hcoeff, map_zero]
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (row p (y j))
          (f := fun t : Fin (n-j+1) => x t.val)
      · intro a b hab
        exact Fin.ext (hx hab)
      · intro t
        exact hgrid t.val j (by omega)
      · simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hrow_degree
  ext i j
  by_cases hi : n < i
  · simp only [coefficient_zero_above hdegree hi, coeff_zero]
  · have hcoeff : p.coeff i = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p.coeff i)
          (f := fun t : Fin (n+1) => y t.val)
      · intro a b hab
        exact Fin.ext (hy hab)
      · intro t
        have ht := congrArg (fun q : Polynomial K => q.coeff i)
          (hrows t.val (by omega))
        simpa only [row, coeff_map, coe_evalRingHom, coeff_zero] using ht
      · simpa only [Fintype.card_fin] using
          lt_of_le_of_lt (coefficient_degree hdegree) (by omega : n-i < n+1)
    simp only [hcoeff, coeff_zero]

theorem triangular_degree_sub {p q : Polynomial (Polynomial K)} {n : ℕ}
    (hp : TriangularDegree p n) (hq : TriangularDegree q n) :
    TriangularDegree (p-q) n := by
  intro i j hij
  simp only [coeff_sub, hp i j hij, hq i j hij, sub_self]

theorem triangular_unique (p q : Polynomial (Polynomial K)) (n : ℕ)
    (x y : ℕ → K) (hx : Function.Injective x) (hy : Function.Injective y)
    (hp : TriangularDegree p n) (hq : TriangularDegree q n)
    (hgrid : ∀ i j : ℕ, i+j ≤ n → (row p (y j)).eval (x i) =
      (row q (y j)).eval (x i)) : p = q := by
  apply sub_eq_zero.mp
  apply triangular_zero (p-q) n x y hx hy (triangular_degree_sub hp hq)
  intro i j hij
  change ((p-q).map (evalRingHom (y j))).eval (x i) = 0
  rw [Polynomial.map_sub, eval_sub]
  exact sub_eq_zero.mpr (hgrid i j hij)

/-- The report's shifted 406-point grid, with no numerical resultant premise
hidden in the conclusion. Equality of the 406 exact values must be supplied. -/
theorem degree27_certificate [CharZero K]
    (p q : Polynomial (Polynomial K))
    (hp : TriangularDegree p 27) (hq : TriangularDegree q 27)
    (hgrid : ∀ i j : ℕ, i+j ≤ 27 → (row p (j : K)).eval (2+(i : K)) =
      (row q (j : K)).eval (2+(i : K))) : p = q := by
  apply triangular_unique p q 27 (fun i => 2+(i : K)) (fun j => (j : K))
      (fun a b h => Nat.cast_injective (add_left_cancel h)) Nat.cast_injective hp hq
  exact hgrid
end ArithCoh.Parshin.MovingQuartic
