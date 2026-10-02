module

public import RequestProject.PNCohomology.PNMain
public import RequestProject.PNCohomology.CanonicalAdapter
public import RequestProject.SheafCohomology.P1SheafCohomologyCorollaries

/-!
# Iteration 3: the case `N = 1` agrees with the earlier `ℙ¹` computation

Through the sheaf isomorphism `P1Comparison : PNTwist R 1 n ≅ P1Twist R n` of iteration 2, the
cohomology `H^q(ℙ¹_R, O(n))` of the general construction is identified with the cohomology of the
earlier `ℙ¹` twisting sheaf (`pn1_sheafH_addEquiv`).  The general bases match the earlier ones:

* `card_H0Idx_one`: for `n ≥ 0` the `H⁰` index set of the general theorem has
  `P1Cech.h0rank n = n + 1` elements;
* `card_TopIdx_one`: for every `n` the top index set has `P1Cech.h1rank n = max(-n-1, 0)` elements;
* `pn1_sheafH0_agree`, `pn1_sheafH1_agree`: the composite of the general `H⁰`/`H¹` computation,
  the comparison isomorphism and the earlier computations `P1Twist_sheafH0_free`,
  `P1Twist_sheafH1_free` is an additive equivalence between the two coordinate modules, whose
  index sets have the same cardinality.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Projective ArithCoh.Curves ArithCoh.P1Geom

variable {R : Type} [CommRing R]

/-- **`H^q(ℙ¹_R, O(n))` of the general construction equals that of the earlier `ℙ¹` sheaf**, via
the iteration-2 comparison isomorphism `P1Comparison`. -/
def pn1_sheafH_addEquiv (n : ℤ) (q : ℕ) :
    HR (pnBase R 1) (PNTwist R 1 n) q ≃+ (twistAb R n).H' q ⊤ :=
  sheafH'_congr R ((SheafOfModules.toSheaf _).mapIso (P1Comparison R n)) q ⊤

/-- For `n ≥ 0`, the general `H⁰` index set for `N = 1` has `h0rank n = n + 1` elements. -/
theorem card_H0Idx_one (n : ℤ) (hn : 0 ≤ n) :
    Fintype.card (H0Idx 1 n.toNat) = P1Cech.h0rank n := by
  rw [card_H0Idx, Nat.choose_one_right, P1Cech.h0rank]
  omega

/-- For every `n`, the general top index set for `N = 1` has `h1rank n = max(-n-1, 0)` elements. -/
theorem card_TopIdx_one (n : ℤ) : Fintype.card (TopIdx 1 n) = P1Cech.h1rank n := by
  by_cases hn : n ≤ -((1 : ℕ) + 1 : ℤ)
  · rw [card_TopIdx 1 n hn, Nat.choose_one_right, P1Cech.h1rank]
  · haveI := topIdx_isEmpty (N := 1) (n := n) (by push_cast at hn ⊢; omega)
    rw [Fintype.card_eq_zero, P1Cech.h1rank]
    push_cast at hn
    omega

/-- **`H⁰` agreement for `N = 1`**: the general computation, transported through
`P1Comparison`, and the earlier computation `P1Twist_sheafH0_free` give an additive equivalence
between coordinate modules indexed by sets of the same size (`card_H0Idx_one`). -/
def pn1_sheafH0_agree (n : ℤ) (hn : 0 ≤ n) :
    (H0Idx 1 n.toNat →₀ R) ≃+ (Fin (P1Cech.h0rank n) → R) :=
  (pn_sheafH0_equiv_finsupp (R := R) Nat.one_pos n hn).toAddEquiv.symm.trans
    ((pn1_sheafH_addEquiv n 0).trans (P1Twist_sheafH0_free R n))

/-- **`H¹` agreement for `N = 1`**: the general top-degree computation, transported through
`P1Comparison`, and the earlier computation `P1Twist_sheafH1_free` give an additive equivalence
between coordinate modules indexed by sets of the same size (`card_TopIdx_one`). -/
def pn1_sheafH1_agree (n : ℤ) :
    (TopIdx 1 n →₀ R) ≃+ (Fin (P1Cech.h1rank n) → R) :=
  (pn_sheafHN_equiv (R := R) Nat.one_pos n).toAddEquiv.symm.trans
    ((pn1_sheafH_addEquiv n 1).trans (P1Twist_sheafH1_free R n))

end ArithCoh.PNCoh
