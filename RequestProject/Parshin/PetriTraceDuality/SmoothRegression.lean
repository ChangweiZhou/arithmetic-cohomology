import RequestProject.Parshin.Petri_branch_2.ThickFibre
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
open MvPolynomial
abbrev RegressionRing := MvPolynomial (Fin 2) (ZMod 23)

/-- Reduction of the affine plane equation at a=25 modulo 23. -/
def regressionEquation : RegressionRing :=
  3*(X 0-(X 1)^2)^2+2*((X 0)^4+(X 1)^4+1)
def regressionDx : RegressionRing := 8*(X 0)^3+6*X 0-6*(X 1)^2
def regressionDy : RegressionRing := 20*(X 1)^3-12*X 0*X 1

lemma regression_is_original_reduction : regressionEquation=
    Petri_branch_2.quarticFamily (25:RegressionRing) (X 0) (X 1) 1 := by
  have h23 : (23:RegressionRing)=0 := by
    change C (23:ZMod 23)=0
    rw [show (23:ZMod 23)=0 by decide,map_zero]
  unfold regressionEquation Petri_branch_2.quarticFamily
  linear_combination -((X 0-(X 1)^2)^2+(X 0)^4+(X 1)^4+1)*h23

lemma regression_partials : pderiv 0 regressionEquation=regressionDx ∧
    pderiv 1 regressionEquation=regressionDy := by
  have h2 (k : Fin 2) : pderiv k (2:RegressionRing)=0 := by
    change pderiv k (C (2:ZMod 23))=0; simp
  have h3 (k : Fin 2) : pderiv k (3:RegressionRing)=0 := by
    change pderiv k (C (3:ZMod 23))=0; simp
  constructor <;>
    simp [h2,h3,regressionEquation,regressionDx,regressionDy,pderiv_pow,pderiv_mul] <;> ring

/-- A small explicit Bezout certificate replaces the source's opaque CAS
Groebner receipt. It excludes affine singular points over every extension. -/
lemma affine_bezout :
    (-11+10*X 0*(X 1)^2+9*(X 0)^2)*regressionEquation+
    (11*(X 1)^2-9*X 0+9*(X 0)^2*(X 1)^2-8*(X 0)^3)*regressionDx+
    (-2*X 1+9*X 0*(X 1)^3+10*(X 0)^2*X 1)*regressionDy=1 := by
  have h23 : (23:RegressionRing)=0 := by
    change C (23:ZMod 23)=0
    rw [show (23:ZMod 23)=0 by decide,map_zero]
  unfold regressionEquation regressionDx regressionDy
  linear_combination (-1+10*X 0*(X 1)^2+10*X 0*(X 1)^6-3*(X 0)^2+
    (X 0)^2*(X 1)^4+2*(X 0)^3*(X 1)^2-5*(X 0)^4+
    4*(X 0)^5*(X 1)^2-2*(X 0)^6-7*(X 1)^4)*h23

theorem affine_jacobian_ideal_top :
    Ideal.span ({regressionEquation,pderiv 0 regressionEquation,
      pderiv 1 regressionEquation} : Set RegressionRing)=⊤ := by
  rcases regression_partials with ⟨hx,hy⟩
  rw [hx,hy]
  apply (Ideal.eq_top_iff_one _).mpr
  rw [←affine_bezout]
  apply Ideal.add_mem
  · apply Ideal.add_mem
    · apply Ideal.mul_mem_left; exact Ideal.subset_span (by simp)
    · apply Ideal.mul_mem_left; exact Ideal.subset_span (by simp)
  · apply Ideal.mul_mem_left; exact Ideal.subset_span (by simp)

/-- The affine Jacobian certificate persists after every coefficient extension. -/
theorem no_affine_critical_point {K : Type*} [Field K] [Algebra (ZMod 23) K]
    (x y : K) :
    ¬ (eval₂ (algebraMap (ZMod 23) K) ![x,y] regressionEquation=0 ∧
       eval₂ (algebraMap (ZMod 23) K) ![x,y] regressionDx=0 ∧
       eval₂ (algebraMap (ZMod 23) K) ![x,y] regressionDy=0) := by
  rintro ⟨hF,hx,hy⟩
  have h := congrArg (eval₂Hom (algebraMap (ZMod 23) K) ![x,y]) affine_bezout
  simp only [map_add,map_mul,map_one] at h
  simp only [coe_eval₂Hom,hF,hx,hy,mul_zero,add_zero] at h
  exact zero_ne_one h

def regressionHomogeneous : MvPolynomial (Fin 3) (ZMod 23) :=
  3*(X 0*X 2-(X 1)^2)^2+2*((X 0)^4+(X 1)^4+(X 2)^4)
def infinityMap : MvPolynomial (Fin 3) (ZMod 23) →+* RegressionRing :=
  eval₂Hom C ![X 0,X 1,0]

lemma actual_infinity_partials :
    infinityMap (pderiv 0 regressionHomogeneous)=8*(X 0)^3 ∧
    infinityMap (pderiv 1 regressionHomogeneous)=20*(X 1)^3 := by
  have h2 (k : Fin 3) : pderiv k (2:MvPolynomial (Fin 3) (ZMod 23))=0 := by
    change pderiv k (C (2:ZMod 23))=0; simp
  have h3 (k : Fin 3) : pderiv k (3:MvPolynomial (Fin 3) (ZMod 23))=0 := by
    change pderiv k (C (3:ZMod 23))=0; simp
  have hnum (n : ℕ) :
      (bind₁ ![X 0,X 1,0]) (n:MvPolynomial (Fin 3) (ZMod 23))=(n:RegressionRing) := by
    change eval₂Hom C ![X 0,X 1,0] (C (n:ZMod 23))=C (n:ZMod 23)
    rw [eval₂Hom_C]
  have hn2 := hnum 2
  have hn3 := hnum 3
  have hn4 := hnum 4
  norm_num only [Nat.cast_ofNat] at hn2 hn3 hn4
  constructor <;>
    simp [infinityMap,regressionHomogeneous,h2,h3,hn2,hn3,hn4,pderiv_pow,pderiv_mul] <;> ring

end ArithCoh.Parshin.PetriTraceDuality
