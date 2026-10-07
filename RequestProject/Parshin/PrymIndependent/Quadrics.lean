module
public import Mathlib.LinearAlgebra.Matrix.Block
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymIndependent

variable {R : Type*} [CommRing R]

/-- The coefficients of the product of two linear forms in three variables.
The quadratic coordinate order is `xy,xz,yz,x²,y²,z²`. -/
def quadraticProduct (u v : Fin 3 → R) : Fin 6 → R :=
  ![u 0 * v 1 + u 1 * v 0,
    u 0 * v 2 + u 2 * v 0,
    u 1 * v 2 + u 2 * v 1,
    u 0 * v 0, u 1 * v 1, u 2 * v 2]

/-- Actual coefficient columns of `xy,xz,yz,xw,yw,zw`, where
`w=a*x+b*y+c*z`. No geometric sections are assumed by this definition. -/
def sixProducts (a b c : R) : Fin 6 → (Fin 6 → R) :=
  ![quadraticProduct ![1,0,0] ![0,1,0],
    quadraticProduct ![1,0,0] ![0,0,1],
    quadraticProduct ![0,1,0] ![0,0,1],
    quadraticProduct ![1,0,0] ![a,b,c],
    quadraticProduct ![0,1,0] ![a,b,c],
    quadraticProduct ![0,0,1] ![a,b,c]]

/-- Six-product coefficient matrix, in `xy,xz,yz,x²,y²,z²` row order. -/
def sixProductMatrix (a b c : R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,b,a,0;
     0,1,0,c,0,a;
     0,0,1,0,c,b;
     0,0,0,a,0,0;
     0,0,0,0,b,0;
     0,0,0,0,0,c]

theorem sixProductMatrix_col (a b c : R) :
    (sixProductMatrix a b c).col = sixProducts a b c := by
  ext j i
  fin_cases j <;> fin_cases i <;>
    simp [sixProductMatrix, sixProducts, quadraticProduct, Matrix.col]

theorem sixProductMatrix_upperTriangular (a b c : R) :
    (sixProductMatrix a b c).BlockTriangular id := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [sixProductMatrix]

/-- A concrete determinant certificate for the six product columns. -/
theorem sixProductMatrix_det (a b c : R) :
    (sixProductMatrix a b c).det = a * b * c := by
  rw [Matrix.det_of_upperTriangular (sixProductMatrix_upperTriangular a b c)]
  simp [sixProductMatrix, Fin.prod_univ_succ, mul_assoc]

theorem sixProductMatrix_isUnit (a b c : R)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    IsUnit (sixProductMatrix a b c) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [sixProductMatrix_det]
  exact (ha.mul hb).mul hc

/-- The six-product map is surjective over any commutative ring when all
three coefficients of the fourth linear form are units. -/
theorem sixProductMatrix_surjective (a b c : R)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    Function.Surjective (sixProductMatrix a b c).mulVec := by
  exact Matrix.mulVec_surjective_iff_isUnit.mpr
    (sixProductMatrix_isUnit a b c ha hb hc)

/-- These six actual product coefficient vectors span all formal quadrics. -/
theorem sixProducts_span (a b c : R)
    (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    Submodule.span R (Set.range (sixProducts a b c)) = ⊤ := by
  rw [← sixProductMatrix_col, ← Matrix.range_mulVecLin]
  exact LinearMap.range_eq_top.mpr (sixProductMatrix_surjective a b c ha hb hc)

/-- The geometric adapter requires actual specified source product sections,
an actual target frame, and their six coordinate identities. Neither rank nor
surjectivity is a hypothesis. Plane-quartic, theta-characteristic, and stable
lattice geometry are not constructed in this algebraic theorem. -/
theorem realized_sixProducts_surjective
    {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (a b c : R) (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c)
    (mu : V →ₗ[R] W) (products : Fin 6 → V)
    (target : W ≃ₗ[R] (Fin 6 → R))
    (hproducts : ∀ j, target (mu (products j)) = sixProducts a b c j) :
    Function.Surjective mu := by
  intro w
  obtain ⟨v, hv⟩ := sixProductMatrix_surjective a b c ha hb hc (target w)
  refine ⟨∑ j : Fin 6, v j • products j, target.injective ?_⟩
  calc
    target (mu (∑ j : Fin 6, v j • products j)) =
        ∑ j : Fin 6, v j • sixProducts a b c j := by simp [hproducts]
    _ = (sixProductMatrix a b c).mulVec v := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct]
      apply Finset.sum_congr rfl
      intro j hj
      rw [← sixProductMatrix_col]
      simp [Matrix.col, mul_comm]
    _ = target w := hv

end ArithCoh.Parshin.PrymIndependent
