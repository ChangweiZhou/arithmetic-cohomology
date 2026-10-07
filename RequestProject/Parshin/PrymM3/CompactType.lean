module
public import RequestProject.Parshin.PrymIndependent.Quadrics
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3

variable {R : Type*} [CommRing R]

/-- Elliptic coordinates `(regular,double pole)` followed by genus-two
coordinates `(three regular,simple pole,double pole)`. -/
def componentMatching : (Fin 7 → R) →ₗ[R] R where
  toFun v := v 1 - v 6
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

/-- Explicit matching submodule; actual curve cohomology is an external input. -/
def compactTarget := LinearMap.ker (componentMatching (R := R))

/-- Coordinates are `(elliptic regular,three genus-two regular,simple pole,
shared double pole)`. -/
def componentGlue : (Fin 6 → R) →ₗ[R] compactTarget (R := R) where
  toFun s := ⟨![s 0,s 5,s 1,s 2,s 3,s 4,s 5], by simp [compactTarget,componentMatching]⟩
  map_add' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl
  map_smul' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl

/-- Six coordinates are proved independent and spanning in the matching space. -/
def compactCoordinateEquiv : (Fin 6 → R) ≃ₗ[R] compactTarget (R := R) where
  __ := componentGlue
  invFun v := ![v.val 0,v.val 2,v.val 3,v.val 4,v.val 5,v.val 1]
  left_inv := by intro v; ext i; fin_cases i <;> rfl
  right_inv := by
    intro v
    have hv : v.val 1 = v.val 6 := sub_eq_zero.mp v.property
    apply Subtype.ext; ext i; fin_cases i <;> simp [componentGlue,hv]

/-- Actual six-column template for the two-step pole filtration.
The first four columns give component-supported regular products. The fifth
has a nonzero simple-pole coefficient `t`; the last has shared double pole 1.
The unspecified lower coefficients remain arbitrary. -/
def compactProductMatrix (t e h : R) (s p : Fin 3 → R) : Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,0,0,e;
     0,1,0,0,s 0,p 0;
     0,0,1,0,s 1,p 1;
     0,0,0,1,s 2,p 2;
     0,0,0,0,t,h;
     0,0,0,0,0,1]

theorem compactProductMatrix_upperTriangular (t e h : R) (s p : Fin 3 → R) :
    (compactProductMatrix t e h s p).BlockTriangular id := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [compactProductMatrix]

/-- Spanning is controlled only by the genuine simple-pole coefficient. -/
theorem compactProductMatrix_det (t e h : R) (s p : Fin 3 → R) :
    (compactProductMatrix t e h s p).det = t := by
  rw [Matrix.det_of_upperTriangular (compactProductMatrix_upperTriangular t e h s p)]
  simp [compactProductMatrix,Fin.prod_univ_succ]

theorem compactProductMatrix_isUnit (t e h : R) (s p : Fin 3 → R) (ht : IsUnit t) :
    IsUnit (compactProductMatrix t e h s p) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [compactProductMatrix_det]
  exact ht

theorem compactProductMatrix_surjective (t e h : R) (s p : Fin 3 → R) (ht : IsUnit t) :
    Function.Surjective (compactProductMatrix t e h s p).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (compactProductMatrix_isUnit t e h s p ht)

/-- Adapter to actual source products and actual component restrictions.
It assumes a target coordinate equivalence, the six individual coordinate
identities and a unit simple-pole coefficient. Multiplication-map rank,
image spanning and packet surjectivity are proved, not assumed. -/
theorem realized_compact_products_surjective
    {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (t e h : R) (s p : Fin 3 → R) (ht : IsUnit t)
    (mu : V →ₗ[R] W) (products : Fin 6 → V)
    (target : W ≃ₗ[R] compactTarget (R := R))
    (hproducts : ∀ j, target (mu (products j)) =
      componentGlue ((compactProductMatrix t e h s p).col j)) :
    Function.Surjective mu := by
  let coords : W ≃ₗ[R] (Fin 6 → R) := target.trans compactCoordinateEquiv.symm
  have hc : ∀ j, coords (mu (products j)) = (compactProductMatrix t e h s p).col j := by
    intro j
    change compactCoordinateEquiv.symm (target (mu (products j))) = _
    rw [hproducts]
    exact compactCoordinateEquiv.symm_apply_apply _
  intro w
  obtain ⟨v,hv⟩ := compactProductMatrix_surjective t e h s p ht (coords w)
  refine ⟨∑ j : Fin 6, v j • products j, coords.injective ?_⟩
  calc
    coords (mu (∑ j : Fin 6, v j • products j)) =
        ∑ j : Fin 6, v j • (compactProductMatrix t e h s p).col j := by simp [hc]
    _ = (compactProductMatrix t e h s p).mulVec v := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.col]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _
    _ = coords w := hv

end ArithCoh.Parshin.PrymM3
