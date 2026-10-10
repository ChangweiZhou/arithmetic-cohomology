import RequestProject.Parshin.PetriTraceDuality.ResidueDuality

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriTraceDuality
variable {R : Type*} [CommRing R] [Nontrivial R]

def companion (c : Fin 4 → R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,0,0,-c 0;1,0,0,-c 1;0,1,0,-c 2;0,0,1,-c 3]

lemma root_four_basis (c : Fin 4 → R) : root c^4=
    -(c 0) • basis c 0-(c 1) • basis c 1-(c 2) • basis c 2-(c 3) • basis c 3 := by
  have h := root_relation c
  simp only [basis_apply,Algebra.smul_def,map_neg] at h ⊢
  simp only [show (0:Fin 4).val=0 by rfl,show (1:Fin 4).val=1 by rfl,
    show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,pow_zero,pow_one]
  linear_combination h

lemma companion_actual (c : Fin 4 → R) :
    Algebra.leftMulMatrix (basis c) (root c)=companion c := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,basis_apply]
  fin_cases j
  · change ((basis c).repr (root c*root c^0)) i=companion c i 0
    have hp : root c*root c^0=basis c 1 := by rw [basis_apply]; simp
    rw [hp]; fin_cases i <;> simp [companion]
  · change ((basis c).repr (root c*root c^1)) i=companion c i 1
    have hp : root c*root c^1=basis c 2 := by rw [basis_apply]; simp [pow_two]
    rw [hp]; fin_cases i <;> simp [companion]
  · change ((basis c).repr (root c*root c^2)) i=companion c i 2
    have hp : root c*root c^2=basis c 3 := by rw [basis_apply]; simp [pow_succ,mul_comm]
    rw [hp]; fin_cases i <;> simp [companion]
  · change ((basis c).repr (root c*root c^3)) i=companion c i 3
    have hp : root c*root c^3=root c^4 := by simp [pow_succ,mul_comm]
    rw [hp,root_four_basis]; fin_cases i <;> simp [companion]

lemma trace_power (c : Fin 4 → R) (n : ℕ) :
    Algebra.trace R (Quartic c) (root c^n)=Matrix.trace (companion c^n) := by
  rw [Algebra.trace_eq_matrix_trace (basis c),map_pow,companion_actual]

/-- The actual different element is the formal derivative evaluated at the root. -/
def different (c : Fin 4 → R) : Quartic c :=
  (Polynomial.aeval (root c)) (monicQuartic c).derivative
lemma different_formula (c : Fin 4 → R) : different c=
    (4:R) • root c^3+(3*c 3) • root c^2+(2*c 2) • root c+(c 1) • (1:Quartic c) := by
  simp [different,monicQuartic,Polynomial.derivative_pow,Algebra.smul_def,
    ←AdjoinRoot.algebraMap_eq] <;> ring

/-- Universal intrinsic trace/residue identity on the actual monogenic algebra. -/
theorem trace_eq_residue_different (c : Fin 4 → R) (g : Quartic c) :
    Algebra.trace R (Quartic c) g=residue c (different c*g) := by
  have he : Algebra.trace R (Quartic c)=
      (residue c).comp (LinearMap.mulLeft R (different c)) := by
    apply (basis c).ext
    intro i
    rcases residue_powers c with ⟨h0,h1,h2,h3,h4,h5,h6⟩
    rw [LinearMap.comp_apply,LinearMap.mulLeft_apply,basis_apply,trace_power,different_formula]
    simp only [add_mul,Algebra.smul_mul_assoc,←pow_add,←pow_succ',one_mul,map_add,map_smul,smul_eq_mul]
    have hu : residue c (1:Quartic c)=0 := by simpa only [pow_zero] using h0
    have ht : residue c (root c)=0 := by simpa only [pow_one] using h1
    fin_cases i <;>
      simp only [show (0:Fin 4).val=0 by rfl,show (1:Fin 4).val=1 by rfl,
        show (2:Fin 4).val=2 by rfl,show (3:Fin 4).val=3 by rfl,Nat.reduceAdd,
        h0,h1,h2,h3,h4,h5,h6,hu,ht] <;>
      norm_num [companion,Matrix.trace,Matrix.mul_apply,pow_succ,Fin.sum_univ_succ] <;> ring
  exact LinearMap.congr_fun he g

end ArithCoh.Parshin.PetriTraceDuality
