import RequestProject.Parshin.PetriTraceDuality.QuarticAlgebra
import Mathlib.LinearAlgebra.Matrix.BilinearForm

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

def residueGram (c : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,1;0,0,1,-c 3;0,1,-c 3,(c 3)^2-c 2;
    1,-c 3,(c 3)^2-c 2,-(c 3)^3+2*c 2*c 3-c 1]

theorem actual_residue_gram (c : Fin 4 → R) (i j : Fin 4) :
    residue c (basis c i*basis c j)=residueGram c i j := by
  rcases residue_powers c with ⟨h0,h1,h2,h3,h4,h5,h6⟩
  rw [basis_apply,basis_apply,←pow_add]
  have hu : residue c (1:Quartic c)=0 := by simpa only [pow_zero] using h0
  have ht : residue c (root c)=0 := by simpa only [pow_one] using h1
  fin_cases i <;> fin_cases j <;> norm_num [residueGram,h0,h1,h2,h3,h4,h5,h6,ht,hu]

theorem residueGram_det (c : Fin 4 → R) : (residueGram c).det=1 := by
  have hm : (residueGram c).submatrix Fin.succ (3:Fin 4).succAbove=
      ( !![0,0,1;0,1,-c 3;1,-c 3,(c 3)^2-c 2] : Matrix (Fin 3) (Fin 3) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hrow (j : Fin 4) : residueGram c 0 j=if j=3 then 1 else 0 := by
    fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero]
  simp_rw [hrow,mul_ite,mul_one,mul_zero,ite_mul,zero_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  norm_num
  rw [hm,Matrix.det_fin_three]
  norm_num <;> (change (1:R)*1=1; simp)

def residuePairing (c : Fin 4 → R) : Quartic c →ₗ[R] Module.Dual R (Quartic c) :=
  (LinearMap.compRight R (residue c)).comp (LinearMap.mul R (Quartic c))

lemma residuePairing_apply (c : Fin 4 → R) (u v : Quartic c) :
    residuePairing c u v=residue c (u*v) := rfl

/-- The actual finite-flat residue pairing identifies the quotient with its
linear dual, in all characteristics and without separability. -/
def residueEquiv (c : Fin 4 → R) : Quartic c ≃ₗ[R] Module.Dual R (Quartic c) :=
  (Matrix.toLinearEquiv (basis c) (residueGram c)
    (by rw [residueGram_det]; exact isUnit_one)).trans (basis c).toDualEquiv

theorem residueEquiv_eq_pairing (c : Fin 4 → R) :
    (residueEquiv c).toLinearMap=residuePairing c := by
  apply (basis c).ext
  intro j
  apply (basis c).ext
  intro i
  simp only [residueEquiv,LinearEquiv.trans_apply,LinearEquiv.coe_toLinearMap,
    Module.Basis.toDualEquiv_apply,Module.Basis.toDual_apply_left,
    Matrix.toLinearEquiv_apply,Matrix.toLin_apply,Module.Basis.equivFun_apply,
    Module.Basis.equivFun_symm_apply,Module.Basis.repr_self]
  rw [residuePairing_apply,actual_residue_gram]
  simp only [Matrix.mulVec,dotProduct,map_sum,map_smul,Finsupp.finset_sum_apply,
    Finsupp.smul_apply,Module.Basis.repr_self,Finsupp.single_apply]
  simp only [smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←actual_residue_gram,mul_comm]
  exact actual_residue_gram c j i

end ArithCoh.Parshin.PetriTraceDuality
