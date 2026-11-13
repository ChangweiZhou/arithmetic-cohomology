module

public import RequestProject.PNCohomology.StandardCechCoverCore

/-! Original actual projective Cech row declarations with narrow imports.
Verification status is recorded in source-bound receipts under verification/.
No positive-degree comparison, smart-truncation exactness or finite-model claim. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Finset
open ArithCoh.Projective

namespace ArithCoh.Projective
abbrev Xn {R : Type} [CommRing R] {N : ℕ} (i : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) R := MvPolynomial.X i

variable {R : Type} [CommRing R] {N : ℕ}
lemma Xn_mem (i : Fin (N + 1)) : Xn (R := R) (N := N) i ∈ grading R N 1 :=
  coordinate_mem R N i
end ArithCoh.Projective

namespace ArithCoh.PNCoh
variable {R : Type} [CommRing R] {N : ℕ}

variable (R N) in
/-- The monomial `X_I = ∏_{i ∈ I} X_i`. -/
abbrev Xprod (I : Finset (Fin (N + 1))) : MvPolynomial (Fin (N + 1)) R := ∏ i ∈ I, Xn i

/-- `X_I` is homogeneous of degree `|I|`. -/
lemma Xprod_mem (I : Finset (Fin (N + 1))) : Xprod R N I ∈ grading R N I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simpa [Xprod] using (SetLike.GradedOne.one_mem : (1 : MvPolynomial (Fin (N + 1)) R) ∈ grading R N 0)
  | insert a I ha ih =>
    rw [Xprod, prod_insert ha, card_insert_of_notMem ha, show I.card + 1 = 1 + I.card from add_comm _ _]
    exact SetLike.mul_mem_graded (Xn_mem a) ih

/-- **(A2)** `⋂_{i ∈ I} D₊(X_i) = D₊(X_I)` for every finite set of indices. -/
theorem stdInter_eq_basicOpen (I : Finset (Fin (N + 1))) :
    stdInter R N I = Proj.basicOpen (grading R N) (Xprod R N I) := by
  induction I using Finset.induction_on with
  | empty => simp [stdInter, Xprod]
  | insert a I ha ih =>
    simp only [stdInter, Xprod] at ih ⊢
    rw [inf_insert, prod_insert ha, Proj.basicOpen_mul, ← ih]
    rfl

/-- **(A2)** For `I ≠ ∅`, `D₊(X_I)` is affine. -/
theorem isAffineOpen_stdInter {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    IsAffineOpen (stdInter R N I) := by
  rw [stdInter_eq_basicOpen]
  exact Proj.isAffineOpen_basicOpen _ _ (Xprod_mem I) (card_pos.2 hI)

end ArithCoh.PNCoh
