import RequestProject.Parshin.PetriTraceDuality.IntrinsicTrace
import RequestProject.Parshin.IterationForty.QuarticAlgebra
import Mathlib.RingTheory.Discriminant

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Trace degeneration is entirely multiplication by the different element. -/
theorem traceMatrix_factorization (c : Fin 4 → R) :
    Algebra.traceMatrix R (basis c)=residueGram c*Algebra.leftMulMatrix (basis c) (different c) := by
  ext i j
  rw [Algebra.traceMatrix_apply,Algebra.traceForm_apply,trace_eq_residue_different]
  simp only [Matrix.mul_apply,Algebra.leftMulMatrix_eq_repr_mul,←actual_residue_gram]
  calc
    residue c (different c*(basis c i*basis c j)) =
      residue c (basis c i*(∑ k : Fin 4,
        (basis c).repr (different c*basis c j) k • basis c k)) := by
          rw [(basis c).sum_repr]; congr 1; ring
    _ = _ := by
      simp only [Finset.mul_sum,map_sum,Algebra.mul_smul_comm,map_smul,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem intrinsic_discriminant_different (c : Fin 4 → R) :
    Algebra.discr R (basis c)=(Algebra.leftMulMatrix (basis c) (different c)).det := by
  rw [Algebra.discr_def,traceMatrix_factorization,Matrix.det_mul,residueGram_det,one_mul]

lemma trace_recurrence (c : Fin 4 → R) (n : ℕ) :
    Algebra.trace R (Quartic c) (root c^(n+4))+
    c 3*Algebra.trace R (Quartic c) (root c^(n+3))+
    c 2*Algebra.trace R (Quartic c) (root c^(n+2))+
    c 1*Algebra.trace R (Quartic c) (root c^(n+1))+
    c 0*Algebra.trace R (Quartic c) (root c^n)=0 := by
  have h := congrArg (fun z : Quartic c => root c^n*z) (root_relation c)
  have hr : root c^(n+4)+(c 3) • root c^(n+3)+(c 2) • root c^(n+2)+
      (c 1) • root c^(n+1)+(c 0) • root c^n=0 := by
    simp only [Algebra.smul_def] at h ⊢
    linear_combination h
  have ht := congrArg (Algebra.trace R (Quartic c)) hr
  simpa only [map_add,map_smul,smul_eq_mul,map_zero] using ht

def evenCoefficients (B C : R) : Fin 4 → R := ![C,0,B,0]
def evenTraceGram (B C : R) : Matrix (Fin 4) (Fin 4) R :=
  !![4,0,-2*B,0;0,-2*B,0,2*B^2-4*C;
    -2*B,0,2*B^2-4*C,0;0,2*B^2-4*C,0,-2*B^3+6*B*C]

lemma even_trace_powers (B C : R) :
    let c := evenCoefficients B C
    Algebra.trace R (Quartic c) (root c^0)=4 ∧
    Algebra.trace R (Quartic c) (root c^1)=0 ∧
    Algebra.trace R (Quartic c) (root c^2)=-2*B ∧
    Algebra.trace R (Quartic c) (root c^3)=0 ∧
    Algebra.trace R (Quartic c) (root c^4)=2*B^2-4*C ∧
    Algebra.trace R (Quartic c) (root c^5)=0 ∧
    Algebra.trace R (Quartic c) (root c^6)=-2*B^3+6*B*C := by
  let c := evenCoefficients B C
  have hc0 : c 0=C := rfl
  have hc1 : c 1=0 := rfl
  have hc2 : c 2=B := rfl
  have hc3 : c 3=0 := rfl
  have h0 : Algebra.trace R (Quartic c) (root c^0)=4 := by
    rw [trace_power]; norm_num [pow_zero,Matrix.trace,Fin.sum_univ_succ]
  have h1 : Algebra.trace R (Quartic c) (root c^1)=0 := by
    rw [trace_power]; norm_num [hc0,hc1,hc2,hc3,companion,Matrix.trace,Fin.sum_univ_succ]
  have h2 : Algebra.trace R (Quartic c) (root c^2)=-2*B := by
    rw [trace_power]; norm_num [hc0,hc1,hc2,hc3,companion,pow_succ,Matrix.mul_apply,
      Matrix.trace,Fin.sum_univ_succ] <;> ring
  have h3 : Algebra.trace R (Quartic c) (root c^3)=0 := by
    rw [trace_power]; norm_num [hc0,hc1,hc2,hc3,companion,pow_succ,Matrix.mul_apply,
      Matrix.trace,Fin.sum_univ_succ]
  have hu : Algebra.trace R (Quartic c) 1=4 := by simpa only [pow_zero] using h0
  have ht : Algebra.trace R (Quartic c) (root c)=0 := by simpa only [pow_one] using h1
  have r4 := trace_recurrence c 0
  have r5 := trace_recurrence c 1
  have r6 := trace_recurrence c 2
  norm_num [hc0,hc1,hc2,hc3,h0,h1,h2,h3,hu,ht] at r4 r5 r6
  refine ⟨h0,h1,h2,h3,?_,?_,?_⟩
  · linear_combination r4
  · exact r5
  · linear_combination r6-B*r4

lemma even_traceMatrix (B C : R) :
    Algebra.traceMatrix R (basis (evenCoefficients B C))=evenTraceGram B C := by
  rcases even_trace_powers B C with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have hu : Algebra.trace R (Quartic (evenCoefficients B C)) 1=4 := by
    simpa only [pow_zero] using h0
  have ht : Algebra.trace R (Quartic (evenCoefficients B C))
      (root (evenCoefficients B C))=0 := by simpa only [pow_one] using h1
  ext i j
  simp only [Algebra.traceMatrix_apply,Algebra.traceForm_apply,basis_apply,←pow_add]
  fin_cases i <;> fin_cases j <;> norm_num [evenTraceGram,h0,h1,h2,h3,h4,h5,h6,ht,hu]

lemma evenTraceGram_det (B C : R) : (evenTraceGram B C).det=16*C*(B^2-4*C)^2 := by
  have hm0 : (evenTraceGram B C).submatrix Fin.succ (0:Fin 4).succAbove=
      ( !![-2*B,0,2*B^2-4*C;0,2*B^2-4*C,0;
        2*B^2-4*C,0,-2*B^3+6*B*C] : Matrix (Fin 3) (Fin 3) R) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hm2 : (evenTraceGram B C).submatrix Fin.succ (2:Fin 4).succAbove=
      ( !![0,-2*B,2*B^2-4*C;-2*B,0,0;0,2*B^2-4*C,-2*B^3+6*B*C] :
        Matrix (Fin 3) (Fin 3) R) := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h0 : evenTraceGram B C 0 0=4 := rfl
  have h1 : evenTraceGram B C 0 1=0 := rfl
  have h2 : evenTraceGram B C 0 2=-2*B := rfl
  have h3 : evenTraceGram B C 0 3=0 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ]
  norm_num only [h0,h1,h2,h3,Fin.val_zero,Fin.val_succ,mul_zero,zero_mul,
    zero_add,add_zero,pow_zero,one_mul]
  change 4*((evenTraceGram B C).submatrix Fin.succ (0:Fin 4).succAbove).det+
    (-1*0*((evenTraceGram B C).submatrix Fin.succ (1:Fin 4).succAbove).det+
    ((-2*B)*((evenTraceGram B C).submatrix Fin.succ (2:Fin 4).succAbove).det+
    -1*0*((evenTraceGram B C).submatrix Fin.succ (3:Fin 4).succAbove).det))=_
  simp only [mul_zero,zero_mul,zero_add,add_zero]
  rw [hm0,hm2,Matrix.det_fin_three,Matrix.det_fin_three]
  let D : R := 2*B^2-4*C
  let E : R := -2*B^3+6*B*C
  change 4*((-2*B)*D*E-(-2*B)*0*0-0*0*E+0*0*D+D*0*0-D*D*D)+
    (-2*B)*(0*0*E-0*0*D-(-2*B)*(-2*B)*E+(-2*B)*0*0+D*(-2*B)*D-D*0*0)=_
  dsimp only [D,E]
  ring

/-- The intrinsic trace discriminant is the actual polynomial discriminant
for this even monic quartic, with no separability assumption. -/
theorem even_intrinsic_polynomial_discriminant (B C : R) :
    Algebra.discr R (basis (evenCoefficients B C))=
      (IterationForty.quartic B 0 C).discr := by
  rw [Algebra.discr_def,even_traceMatrix,evenTraceGram_det,IterationForty.quartic_discriminant]
  unfold IterationForty.quarticDiscriminant
  ring

end ArithCoh.Parshin.PetriTraceDuality
