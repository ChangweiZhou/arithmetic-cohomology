module
public import RequestProject.Parshin.PrymIndependent.Quadrics
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymM3

variable {R : Type*} [CommRing R]

/-- Normalization coordinates: three regular quadratics, two simple-pole
coefficients, and two double-pole coefficients. The latter must match.
This does not construct the normalization of a curve. -/
def nonseparatingMatching : (Fin 7 → R) →ₗ[R] R where
  toFun v := v 5 - v 6
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp; ring

def nonseparatingTarget := LinearMap.ker (nonseparatingMatching (R := R))

def nonseparatingGlue : (Fin 6 → R) →ₗ[R] nonseparatingTarget (R := R) where
  toFun s := ⟨![s 0,s 1,s 2,s 3,s 4,s 5,s 5], by
    simp [nonseparatingTarget,nonseparatingMatching]⟩
  map_add' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl
  map_smul' := by intros; apply Subtype.ext; ext i; fin_cases i <;> rfl

def nonseparatingCoordinateEquiv : (Fin 6 → R) ≃ₗ[R] nonseparatingTarget (R := R) where
  __ := nonseparatingGlue
  invFun v := ![v.val 0,v.val 1,v.val 2,v.val 3,v.val 4,v.val 5]
  left_inv := by intro v; ext i; fin_cases i <;> rfl
  right_inv := by
    intro v
    have hv : v.val 5 = v.val 6 := sub_eq_zero.mp v.property
    apply Subtype.ext; ext i; fin_cases i <;> simp [nonseparatingGlue,hv]

/-- The two opposite node gluings give simple-pole vectors `(u,v)` and
`(u,-v)`. The last column has matching double-pole coefficient one.
All regular coefficients and its simple-pole coefficients are arbitrary. -/
def nonseparatingProductMatrix (u v h k : R) (a b c : Fin 3 → R) :
    Matrix (Fin 6) (Fin 6) R :=
  !![1,0,0,a 0,b 0,c 0;
     0,1,0,a 1,b 1,c 1;
     0,0,1,a 2,b 2,c 2;
     0,0,0,u,u,h;
     0,0,0,v,-v,k;
     0,0,0,0,0,1]

theorem nonseparatingProductMatrix_det (u v h k : R) (a b c : Fin 3 → R) :
    (nonseparatingProductMatrix u v h k a b c).det = -2 * u * v := by
  simp [nonseparatingProductMatrix,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  ring

/-- The characteristic-two obstruction is retained explicitly as the unit
condition on two; the theorem works over rings when all three factors are units. -/
theorem nonseparatingProductMatrix_isUnit (u v h k : R) (a b c : Fin 3 → R)
    (h2 : IsUnit (2 : R)) (hu : IsUnit u) (hv : IsUnit v) :
    IsUnit (nonseparatingProductMatrix u v h k a b c) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [nonseparatingProductMatrix_det]
  exact ((h2.neg).mul hu).mul hv

theorem nonseparatingProductMatrix_surjective (u v h k : R) (a b c : Fin 3 → R)
    (h2 : IsUnit (2 : R)) (hu : IsUnit u) (hv : IsUnit v) :
    Function.Surjective (nonseparatingProductMatrix u v h k a b c).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr
    (nonseparatingProductMatrix_isUnit u v h k a b c h2 hu hv)

/-- An actual multiplication map is surjective once the six actual products
have these normalization coordinates in a supplied target equivalence.
Multiplication-map rank and image spanning are proved, not assumed.
Curve/root/gluing geometry and the target identification are external. -/
theorem realized_nonseparating_products_surjective
    {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (u v h k : R) (a b c : Fin 3 → R)
    (h2 : IsUnit (2 : R)) (hu : IsUnit u) (hv : IsUnit v)
    (mu : V →ₗ[R] W) (products : Fin 6 → V)
    (target : W ≃ₗ[R] nonseparatingTarget (R := R))
    (hproducts : ∀ j, target (mu (products j)) =
      nonseparatingGlue ((nonseparatingProductMatrix u v h k a b c).col j)) :
    Function.Surjective mu := by
  let coords : W ≃ₗ[R] (Fin 6 → R) := target.trans nonseparatingCoordinateEquiv.symm
  have hc : ∀ j, coords (mu (products j)) =
      (nonseparatingProductMatrix u v h k a b c).col j := by
    intro j
    change nonseparatingCoordinateEquiv.symm (target (mu (products j))) = _
    rw [hproducts]
    exact nonseparatingCoordinateEquiv.symm_apply_apply _
  intro w
  obtain ⟨z,hz⟩ := nonseparatingProductMatrix_surjective u v h k a b c h2 hu hv (coords w)
  refine ⟨∑ j : Fin 6, z j • products j, coords.injective ?_⟩
  calc
    coords (mu (∑ j : Fin 6, z j • products j)) =
        ∑ j : Fin 6, z j • (nonseparatingProductMatrix u v h k a b c).col j := by
      simp [hc]
    _ = (nonseparatingProductMatrix u v h k a b c).mulVec z := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Matrix.col]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _
    _ = coords w := hz

end ArithCoh.Parshin.PrymM3
