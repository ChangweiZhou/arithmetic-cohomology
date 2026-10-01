module

public import RequestProject.SheafCohomology.P1SheafCohomologyCorollaries
public import RequestProject.SheafCohomology.H2Vanishing
public import RequestProject.SheafCohomology.MayerVietorisNaturality

/-!
# Round 3B: vanishing of `H²(ℙ¹_R, O(n))`

All statements concern Mathlib's derived-functor sheaf cohomology `Sheaf.H'` of the abelian sheaf
underlying the Round-3A twisting sheaf `P1Twist R n` on `Proj R[X₀,X₁]`.

* `P1Twist_H1_U₀₁_eq_zero`: `H¹(U₀ ⊓ U₁, O(n)) = 0` (the overlap `D₊(X₀X₁)` is affine and `O(n)`
  is trivial on it);
* `P1Twist_H2_U₀_eq_zero`, `P1Twist_H2_U₁_eq_zero`: `H²(U_i, O(n)) = 0` (affine vanishing of `H²`,
  `H2_subsingleton_of_trivialOn_affine`);
* `P1Twist_sheafH2_eq_zero`: **`H²(ℙ¹_R, O(n)) = 0`**, from the Mayer–Vietoris sequence
  `H¹(U₀ ⊓ U₁) → H²(ℙ¹) → H²(U₀) ⊕ H²(U₁)`.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

lemma isAffineOpen_U₀₁ : IsAffineOpen (U₀ R ⊓ U₁ R) := by
  rw [← basicOpen_Xprod R]
  exact Proj.isAffineOpen_basicOpen (P1Grading R) (Xprod (R := R)) Xprod_mem (by norm_num)

/-- The frame `e₀` trivialises `O(n)` on the opens inside `U₀ ⊓ U₁`. -/
def trivialOn₀₁ (n : ℤ) : TrivialOn (twistAb R n) (U₀ R ⊓ U₁ R) :=
  (trivialOn₀ R n).mono inf_le_left

/-- **`H¹(U₀ ⊓ U₁, O(n)) = 0`** (derived-functor cohomology). -/
theorem P1Twist_H1_U₀₁_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 1 (U₀ R ⊓ U₁ R)) :=
  H1_subsingleton_of_trivialOn_affine.{u} (X := P1Proj R) (F := twistAb R n)
    (isAffineOpen_U₀₁ R) (trivialOn₀₁ R n)

/-- **`H²(U₀, O(n)) = 0`** (derived-functor cohomology). -/
theorem P1Twist_H2_U₀_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 2 (U₀ R)) :=
  H2_subsingleton_of_trivialOn_affine.{u} (X := P1Proj R) (F := twistAb R n)
    (isAffineOpen_U₀ R) (trivialOn₀ R n)

/-- **`H²(U₁, O(n)) = 0`** (derived-functor cohomology). -/
theorem P1Twist_H2_U₁_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 2 (U₁ R)) :=
  H2_subsingleton_of_trivialOn_affine.{u} (X := P1Proj R) (F := twistAb R n)
    (isAffineOpen_U₁ R) (trivialOn₁ R n)

/-- **`H²(ℙ¹_R, O(n)) = 0`** for every `n` (derived-functor sheaf cohomology). -/
theorem P1Twist_sheafH2_eq_zero (n : ℤ) : Subsingleton ((twistAb R n).H' 2 ⊤) := by
  have := H2_union_subsingleton (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R)
    (P1Twist_H1_U₀₁_eq_zero R n) (P1Twist_H2_U₀_eq_zero R n) (P1Twist_H2_U₁_eq_zero R n)
  exact (H'congr R (twistAb R n) 2 (P1_cover R)).toEquiv.subsingleton_congr.1 this

end ArithCoh.P1Geom
