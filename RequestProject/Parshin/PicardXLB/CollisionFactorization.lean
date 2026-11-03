import RequestProject.Parshin.IterationForty.CollisionClassification

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open Polynomial ArithCoh.Parshin.IterationForty
variable {K : Type*} [Field K]

/-- The repeated branch root is explicit in the residue field itself.
No algebraic closure or finite-field sampling is needed. -/
theorem collision_factorization (t : K) (h2 : (2:K)≠0) (h3 : (3:K)≠0)
    (hDelta : 256*t^3-27=0) :
    let r := -4*t/3
    quartic 0 1 t=(X-C r)^2*(X^2+C (2*r)*X+C (3*r^2)) ∧
    r≠0 ∧ (X^2+C (2*r)*X+C (3*r^2)).eval r≠0 ∧
      (X^2+C (2*r)*X+C (3*r^2)).discr≠0 := by
  let r : K := -4*t/3
  have h4 : (4:K)≠0 := by
    have he : (4:K)=2*2 := by ring
    rw [he];exact mul_ne_zero h2 h2
  have hc : -4*r^3=1 := by
    dsimp [r]
    field_simp
    linear_combination hDelta
  have ht : t=3*r^4 := by
    have hr : 3*r= -4*t := by dsimp [r];field_simp
    have hn : -4*(t-3*r^4)=0 := by linear_combination -hr - 3*r*(hc)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (neg_ne_zero.mpr h4))
  have hrne : r≠0 := by intro hr;rw [hr] at hc;norm_num at hc
  have he : quartic 0 1 t=(X-C r)^2*(X^2+C (2*r)*X+C (3*r^2)) := by
    rw [ht,←hc]
    unfold quartic
    simp only [map_zero,map_one,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
    ring
  have h6 : (6:K)≠0 := by
    have hn : (6:K)=2*3 := by ring
    rw [hn];exact mul_ne_zero h2 h3
  have h8 : (8:K)≠0 := by
    have hn : (8:K)=2^3 := by ring
    rw [hn];exact pow_ne_zero _ h2
  have hdeg : (X^2+C (2*r)*X+C (3*r^2):K[X]).degree=2 := by compute_degree!
  refine ⟨he,hrne,?_,?_⟩
  · have hv : (X^2+C (2*r)*X+C (3*r^2):K[X]).eval r=6*r^2 := by simp;ring
    rw [hv];exact mul_ne_zero h6 (pow_ne_zero _ hrne)
  · rw [discr_of_degree_eq_two hdeg]
    norm_num only [coeff_add,coeff_C_mul_X,coeff_C,coeff_X_pow]
    simp only [ite_true,ite_false,zero_add,add_zero]
    have hd : (2*r)^2-4*(3*r^2)*1= -8*r^2 := by ring
    rw [hd]
    exact mul_ne_zero (neg_ne_zero.mpr h8) (pow_ne_zero _ hrne)

end ArithCoh.Parshin.PicardXLB
