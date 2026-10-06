module
public import RequestProject.Parshin.Tangential.Geometry
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
open MvPolynomial
namespace ArithCoh.Parshin.Tangential

/-- Splitting persists along the entire excluded tangential divisor. -/
theorem mixed_factorization {R : Type*} [CommRing R] (s x y z : R) :
    sliceF s 2 x y z = (x*z-y^2-s*(x^2+z^2))*(x*z-y^2+s*(x^2+z^2)) := by unfold sliceF sliceH; ring

/-- Coordinates s,b,y,w, with x=y²+sw already eliminated. -/
def mixedEquation {K : Type*} [CommRing K] : MvPolynomial (Fin 4) K :=
  X 3^2-(((X 2^2+X 0*X 3)^2+1)^2+X 1*(X 2^2+X 0*X 3)^2)

@[simp] theorem partial_nat {K : Type*} [CommRing K] (i : Fin 4) (n : ℕ) : pderiv i (n : MvPolynomial (Fin 4) K) = 0 := Derivation.map_natCast _ n

@[simp] theorem mixed_vec {K : Type*} [CommRing K] (y w : K) : (![0,0,y,w] : Fin 4 → K) 3 = w := rfl

theorem mixed_smoothing {K : Type*} [CommRing K] {y : K} (hy : y^4+1 = 0) :
    eval ![0,0,y,0] (pderiv 1 mixedEquation) = 1 := by
  simp only [mixedEquation,pderiv_mul,pderiv_pow,pderiv_C,pderiv_X,pderiv_one,map_add,map_sub,partial_nat,Pi.single_apply,Fin.ext_iff,
    Matrix.cons_val_two,Matrix.cons_val_zero,Matrix.cons_val_succ,mixed_vec,
    map_mul,map_pow,map_zero,map_one,eval_X,map_natCast,ite_true,ite_false,zero_add,add_zero,
    zero_mul,mul_zero,one_mul,mul_one,zero_pow (by omega : (2:ℕ) ≠ 0)]
  norm_num [Matrix.vecHead,Matrix.vecTail] 
  linear_combination -hy

theorem mixed_hessian {K : Type*} [CommRing K] {y : K} (hy : y^4+1 = 0) :
    Matrix.det (fun i j : Fin 2 => eval ![0,0,y,0]
      (pderiv (![2,3] i) (pderiv (![2,3] j) mixedEquation))) = -64*y^6 := by
  simp only [mixedEquation,Matrix.det_fin_two,pderiv_mul,pderiv_pow,pderiv_C,pderiv_X,pderiv_one,map_add,map_sub,partial_nat,
    Pi.single_apply,Fin.ext_iff,Matrix.cons_val_two,Matrix.cons_val_zero,Matrix.cons_val_succ,mixed_vec,
    map_mul,map_pow,map_zero,map_one,eval_X,map_natCast,ite_true,ite_false,zero_add,add_zero,
    zero_mul,mul_zero,one_mul,mul_one,zero_pow (by omega : (2:ℕ) ≠ 0)]
  norm_num [Matrix.vecHead,Matrix.vecTail]
  have hh : y^2*(y^4+1) = 0 := by rw [hy,mul_zero]
  linear_combination -48*hh

theorem mixed_hessian_nonzero {K : Type*} [Field K] {y : K} (h2 : (2:K) ≠ 0)
    (hy : y^4+1 = 0) : -64*y^6 ≠ 0 := by
  have hc : (64:K) ≠ 0 := by rw [show (64:K) = 2^6 by ring]; exact pow_ne_zero 6 h2
  have hy0 : y ≠ 0 := by intro h; rw [h] at hy; simp at hy
  exact mul_ne_zero (neg_ne_zero.mpr hc) (pow_ne_zero 6 hy0)

theorem four_nodes_genus : (4:ℕ)-2+1 = 3 := by norm_num

theorem mixed_orders (m n : ℝ) : 28*m+4*n = 9*(3*m)+m+4*n := by ring

theorem mixed_hyperelliptic_order {i hyp δ1 m : ℝ} (hi : i = m) (hsep : δ1 = 0)
    (hsplit : i = hyp+2*δ1) : hyp = m := by linarith
end ArithCoh.Parshin.Tangential
