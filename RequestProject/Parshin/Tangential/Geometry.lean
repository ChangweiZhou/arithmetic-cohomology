module
public import RequestProject.Parshin.Tangential.Chart
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.Tangential
variable {R : Type*} [CommRing R]

def sliceH (a x z : R) : R := x^4+a*x^2*z^2+z^4
def sliceF (s a x y z : R) : R := (x*z-y^2)^2-s^2*sliceH a x z
def boundaryShape (s a : R) : R := (1-(a+2)*s^2)*(1-(a-2)*s^2)
def octicDisc (a : R) : R := 2^16*(a^2-4)^4
def planeDisc (s a : R) : R := 2^28*s^28*(a^2-4)^4*(boundaryShape s a)^2
def residual (S a : R) : R := 2^28*(a^2-4)^4*((1-(a+2)*S)*(1-(a-2)*S))^2

def cianiMatrix (s a : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1-(a+2)*s^2,-1-(6-a)*s^2,-1; -1-(6-a)*s^2,1-(a+2)*s^2,1; -1,1,1]
def cofactors (s a : R) : Fin 3 → R :=
  fun i => ((cianiMatrix s a).submatrix i.succAbove i.succAbove).det

theorem ciani_substitution (s a u v t : R) :
    sliceF s a (u+v) t (u-v) =
      (1-(a+2)*s^2)*u^4+(1-(a+2)*s^2)*v^4+t^4+
      2*((-1-(6-a)*s^2)*u^2*v^2-u^2*t^2+v^2*t^2) := by unfold sliceF sliceH; ring

theorem ciani_det (s a : R) : (cianiMatrix s a).det = 16*s^4*(a-2) := by
  simp [cianiMatrix,Matrix.det_fin_three]; ring

theorem ciani_cofactors (s a : R) : cofactors s a = ![-s^2*(a+2),-s^2*(a+2),16*s^2*((a-2)*s^2-1)] := by
  ext i; fin_cases i <;> simp [cofactors,cianiMatrix,Matrix.det_fin_two,Matrix.submatrix_apply,
    Fin.succAbove,Matrix.cons_val_two] <;> ring

theorem ciani_discriminant (s a : R) :
    2^40*(∏ i : Fin 3, cianiMatrix s a i i)*(∏ i : Fin 3, cofactors s a i)^2*(cianiMatrix s a).det^4 =
      2^36*planeDisc s a := by
  rw [ciani_cofactors,ciani_det]
  simp [cianiMatrix,Fin.prod_univ_succ,Matrix.cons_val_two,planeDisc,boundaryShape]
  ring

theorem slice_initial (s a : R) : planeDisc s a = s^28*residual (s^2) a ∧
    residual 0 a = 2^12*octicDisc a := by unfold planeDisc residual boundaryShape octicDisc; constructor <;> ring

theorem transverse_recovery (s : R) : planeDisc s 0 = 2^36*s^28*(1-4*s^4)^2 := by
  unfold planeDisc boundaryShape; ring

theorem reciprocal_slice {t a x y z : ℚ} (ht : t ≠ 0) :
    sliceF (t^2) a x (t*y) z/t^4 = (y^2-(1/t)^2*x*z)^2-sliceH a x z := by
  unfold sliceF sliceH; field_simp <;> ring

theorem separate_boundaries {K : Type*} [Field K] {s a : K} (h4 : (4:K) ≠ 0) (hs : s ≠ 0) :
    ¬ (1-(a+2)*s^2 = 0 ∧ 1-(a-2)*s^2 = 0) := by
  rintro ⟨h1,h2⟩
  have hh : 4*s^2 = 0 := by linear_combination h2-h1
  exact (mul_ne_zero h4 (pow_ne_zero 2 hs)) hh

/-- Squarefreeness of the actual octic follows from its root/derivative
system in every odd characteristic, independently of a discriminant oracle. -/
theorem octic_simple_root {K : Type*} [Field K] {a x : K} (h2 : (2:K) ≠ 0)
    (ha : a^2 ≠ 4) (hroot : x^8+a*x^4+1 = 0) : 8*x^7+4*a*x^3 ≠ 0 := by
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by ring]; exact pow_ne_zero 2 h2
  have hx : x ≠ 0 := by intro hh; rw [hh] at hroot; simp at hroot
  intro hd
  have hprod : (4*x^3)*(2*x^4+a) = 0 := by linear_combination hd
  have hquad : 2*x^4+a = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h4 (pow_ne_zero 3 hx))
  apply ha
  linear_combination (2*x^4+a)*hquad-4*hroot
@[simp] theorem vec_four {K : Type*} [CommRing K] (s a y z : K) : (![s,a,y,z] : Fin 4 → K) 3 = z := rfl

@[simp] theorem partial_nat_general {K : Type*} [CommRing K] (i : Fin 4) (n : ℕ) :
    pderiv i (n : MvPolynomial (Fin 4) K) = 0 := Derivation.map_natCast _ n

def affineSlice {K : Type*} [CommRing K] : MvPolynomial (Fin 4) K :=
  (X 3-X 2^2)^2-X 0^2*(1+X 1*X 3^2+X 3^4)

theorem node_derivatives {K : Type*} [CommRing K] {s a z ε : K} (hz : z^2 = ε) (hε : ε^2 = 1)
    (hparam : s^2*(a+2*ε) = 1) :
    eval ![s,a,0,z] (pderiv 2 (pderiv 2 affineSlice)) = -4*z ∧
    eval ![s,a,0,z] (pderiv 3 (pderiv 2 affineSlice)) = 0 ∧
    eval ![s,a,0,z] (pderiv 3 (pderiv 3 affineSlice)) = -8*s^2*z^2 := by
  have hd2 : pderiv (3:Fin 4) (2:MvPolynomial (Fin 4) K) = 0 := Derivation.map_natCast _ 2
  have hd4 : pderiv (3:Fin 4) (4:MvPolynomial (Fin 4) K) = 0 := Derivation.map_natCast _ 4
  simp only [hd2,hd4,affineSlice,pderiv_mul,pderiv_pow,pderiv_C,pderiv_X,pderiv_one,map_sub,map_add,map_mul,map_pow,map_zero,map_one,map_natCast,eval_X,Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_zero,Matrix.cons_val_succ,vec_four]
  norm_num [Matrix.vecHead,Matrix.vecTail,partial_nat_general]
  simp only [hd2,hd4,map_zero,zero_mul,mul_zero,zero_add,add_zero]
  constructor
  · ring
  have hh : s^2*(a+2*z^2) = 1 := by rw [hz]; exact hparam
  linear_combination -2*hh

/-- Both Hessian directions and the normal smoothing derivative are units
at the finite boundary, after the stated odd-characteristic exclusions. -/
theorem node_hessian_nonzero {K : Type*} [Field K] {s z ε : K}
    (h2 : (2:K) ≠ 0) (hs : s ≠ 0) (hz : z^2 = ε) (hε : ε^2 = 1) :
    (-4*z)*(-8*s^2*z^2) ≠ 0 := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz; rw [← hz] at hε; simp at hε
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2^2 by ring]; exact pow_ne_zero _ h2
  have h8 : (8:K) ≠ 0 := by rw [show (8:K) = 2^3 by ring]; exact pow_ne_zero _ h2
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h4) hz0)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h8) (pow_ne_zero _ hs)) (pow_ne_zero _ hz0))

end ArithCoh.Parshin.Tangential
