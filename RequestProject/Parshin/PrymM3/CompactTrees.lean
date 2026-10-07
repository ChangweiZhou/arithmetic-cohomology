module
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3
variable {R : Type*} [CommRing R]

/-- Chain coordinates: three regular component terms, middle simple pole,
left pole, right pole. The unspecified regular/lower coefficients are arbitrary. -/
def chainProductMatrix (t : R) (a : Fin 3 → R) (b c : Fin 4 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,a 0,b 0,c 0;
     0,1,0,a 1,b 1,c 1;
     0,0,1,a 2,b 2,c 2;
     0,0,0,t,b 3,c 3;
     0,0,0,0,1,0;
     0,0,0,0,0,1]

theorem chainProductMatrix_upperTriangular (t : R) (a : Fin 3 → R) (b c : Fin 4 → R) :
    (chainProductMatrix t a b c).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [chainProductMatrix]

theorem chainProductMatrix_det (t : R) (a : Fin 3 → R) (b c : Fin 4 → R) :
    (chainProductMatrix t a b c).det = t := by
  rw [Matrix.det_of_upperTriangular (chainProductMatrix_upperTriangular t a b c)]
  simp [chainProductMatrix, Fin.prod_univ_succ]

theorem chainProductMatrix_isUnit (t : R) (a : Fin 3 → R) (b c : Fin 4 → R)
    (ht : IsUnit t) : IsUnit (chainProductMatrix t a b c) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [chainProductMatrix_det]
  exact ht

theorem chainProductMatrix_surjective (t : R) (a : Fin 3 → R) (b c : Fin 4 → R)
    (ht : IsUnit t) : Function.Surjective (chainProductMatrix t a b c).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (chainProductMatrix_isUnit t a b c ht)

/-- Three-branch residue matching, without an asserted geometric realization. -/
def starResidueSum : (Fin 3 → R) →ₗ[R] R where
  toFun v := v 0 + v 1 + v 2
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def starResiduePlane := LinearMap.ker (starResidueSum (R := R))

/-- Every zero-sum triple has unique coordinates in r=(1,-1,0), s=(0,1,-1). -/
def starResidueCoordinateEquiv : (Fin 2 → R) ≃ₗ[R] starResiduePlane (R := R) where
  toFun x := ⟨![x 0, -x 0 + x 1, -x 1], by simp [starResiduePlane, starResidueSum]⟩
  invFun u := ![u.val 0, -u.val 2]
  left_inv := by intro x; ext i; fin_cases i <;> simp
  right_inv := by
    intro u
    have hu : u.val 0 + u.val 1 + u.val 2 = 0 := u.property
    apply Subtype.ext
    ext i
    fin_cases i
    · simp
    · simp
      linear_combination -hu
    · simp
  map_add' := by
    intro x y
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' := by
    intro a x
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
    ring

def starResidueR : Fin 3 → R := ![1,-1,0]
def starResidueS : Fin 3 → R := ![0,1,-1]
def starResidueProduct (u v : Fin 3 → R) : Fin 3 → R := fun i => u i * v i

theorem starResidueCoordinateEquiv_expansion (x : Fin 2 → R) :
    (starResidueCoordinateEquiv x).val = x 0 • starResidueR + x 1 • starResidueS := by
  ext i
  fin_cases i <;> simp [starResidueCoordinateEquiv, starResidueR, starResidueS]

theorem starResidueR_square :
    starResidueProduct (starResidueR (R := R)) starResidueR = ![1,1,0] := by
  ext i
  fin_cases i <;> simp [starResidueProduct, starResidueR]

theorem starResidue_mixed :
    starResidueProduct (starResidueR (R := R)) starResidueS = ![0,-1,0] := by
  ext i
  fin_cases i <;> simp [starResidueProduct, starResidueR, starResidueS]

theorem starResidueS_square :
    starResidueProduct (starResidueS (R := R)) starResidueS = ![0,1,1] := by
  ext i
  fin_cases i <;> simp [starResidueProduct, starResidueS]

def starResidueProducts : Fin 3 → (Fin 3 → R) :=
  ![starResidueProduct starResidueR starResidueR,
    starResidueProduct starResidueR starResidueS,
    starResidueProduct starResidueS starResidueS]

/-- Star coordinates: three regular leaf terms followed by three pole
terms. The last three regular blocks are arbitrary; the pole columns are
the actual componentwise products r², rs, s² of the residue-plane generators. -/
def starProductMatrix (a : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,a 0 0,a 0 1,a 0 2;
     0,1,0,a 1 0,a 1 1,a 1 2;
     0,0,1,a 2 0,a 2 1,a 2 2;
     0,0,0,1,0,0;
     0,0,0,1,-1,1;
     0,0,0,0,0,1]

theorem starProductMatrix_lower_columns (a : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    starProductMatrix a (Fin.natAdd 3 i) (Fin.natAdd 3 j) = starResidueProducts j i := by
  fin_cases i <;> fin_cases j <;>
    simp [starProductMatrix, starResidueProducts, starResidueProduct, starResidueR, starResidueS]

theorem starProductMatrix_det (a : Matrix (Fin 3) (Fin 3) R) :
    (starProductMatrix a).det = -1 := by
  simp [starProductMatrix, Matrix.det_succ_column_zero,
    Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.succAbove]

theorem starProductMatrix_isUnit (a : Matrix (Fin 3) (Fin 3) R) :
    IsUnit (starProductMatrix a) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [starProductMatrix_det]
  exact isUnit_neg_one

theorem starProductMatrix_surjective (a : Matrix (Fin 3) (Fin 3) R) :
    Function.Surjective (starProductMatrix a).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (starProductMatrix_isUnit a)

/-- Adapter to actual six source products and an actual target frame for
the chain. It assumes the individual coordinate identities and a unit
middle simple-pole coefficient; rank or spanning is not an input. -/
theorem realized_chain_products_surjective
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (t : R) (a : Fin 3 → R) (b c : Fin 4 → R) (ht : IsUnit t)
    (mu : V →ₗ[R] W) (products : Fin 6 → V) (target : W ≃ₗ[R] (Fin 6 → R))
    (hproducts : ∀ j, target (mu (products j)) = (chainProductMatrix t a b c).col j) :
    Function.Surjective mu := by
  intro w
  obtain ⟨v, hv⟩ := chainProductMatrix_surjective t a b c ht (target w)
  refine ⟨∑ j : Fin 6, v j • products j, target.injective ?_⟩
  calc
    target (mu (∑ j : Fin 6, v j • products j)) =
        ∑ j : Fin 6, v j • (chainProductMatrix t a b c).col j := by simp [hproducts]
    _ = (chainProductMatrix t a b c).mulVec v := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.col]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = target w := hv

/-- Adapter for the star, with arbitrary regular coefficients. The actual
product sections, target frame, and all six coordinate identities remain
geometric inputs; matrix rank and packet surjectivity are proved here. -/
theorem realized_star_products_surjective
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (a : Matrix (Fin 3) (Fin 3) R) (mu : V →ₗ[R] W) (products : Fin 6 → V)
    (target : W ≃ₗ[R] (Fin 6 → R))
    (hproducts : ∀ j, target (mu (products j)) = (starProductMatrix a).col j) :
    Function.Surjective mu := by
  intro w
  obtain ⟨v, hv⟩ := starProductMatrix_surjective a (target w)
  refine ⟨∑ j : Fin 6, v j • products j, target.injective ?_⟩
  calc
    target (mu (∑ j : Fin 6, v j • products j)) =
        ∑ j : Fin 6, v j • (starProductMatrix a).col j := by simp [hproducts]
    _ = (starProductMatrix a).mulVec v := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Matrix.col]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _
    _ = target w := hv

end ArithCoh.Parshin.PrymM3
