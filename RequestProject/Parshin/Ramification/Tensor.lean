module
public import RequestProject.Parshin.Ramification.Invariants
public import Mathlib.Data.Fintype.Perm

/-! # The declared degree-three tensor contraction
Six permutations enumerate S3. The symmetric tensor coefficients use exactly
1, -1/4, (a-b)/6, ab/4 in the manuscript's explicitly declared normalization.
The contraction restriction is an exact ring calculation, not a script check.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Ramification

def sixPermutation (i : Fin 6) : Equiv.Perm (Fin 3) :=
  match i.val with
  | 0 => 1
  | 1 => Equiv.swap 1 2
  | 2 => Equiv.swap 0 1
  | 3 => Equiv.swap 0 1 * Equiv.swap 1 2
  | 4 => Equiv.swap 1 2 * Equiv.swap 0 1
  | _ => Equiv.swap 0 2

theorem sixPermutation_injective : Function.Injective sixPermutation := by
  intro i j h
  have h0 := Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  fin_cases i <;> fin_cases j <;>
    norm_num [sixPermutation,Equiv.swap_apply_def,Equiv.Perm.mul_apply,Fin.ext_iff] at *

theorem sixPermutation_surjective : Function.Surjective sixPermutation := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨sixPermutation_injective,by norm_num [Fintype.card_perm,Nat.factorial]⟩ |>.surjective

def tensorCoefficient {K : Type*} [Field K] (a b : K) (i j k l : Fin 3) : K :=
  match i.val,j.val,k.val,l.val with
  | 2,2,2,2 => 1
  | 0,0,0,1 | 0,0,1,0 | 0,1,0,0 | 1,0,0,0 => -1/4
  | 0,0,1,1 | 0,1,0,1 | 0,1,1,0 | 1,0,0,1 | 1,0,1,0 | 1,1,0,0 => (a-b)/6
  | 0,1,1,1 | 1,0,1,1 | 1,1,0,1 | 1,1,1,0 => a*b/4
  | _,_,_,_ => 0

def permutationTable (i : Fin 6) : Fin 3 → Fin 3 :=
  match i.val with
  | 0 => ![0,1,2]
  | 1 => ![0,2,1]
  | 2 => ![1,0,2]
  | 3 => ![1,2,0]
  | 4 => ![2,0,1]
  | _ => ![2,1,0]

def permutationSign (i : Fin 6) : ℚ := if i=0 ∨ i=3 ∨ i=4 then 1 else -1

theorem permutation_table_correct (i : Fin 6) (r : Fin 3) :
    permutationTable i r = sixPermutation i r := by
  fin_cases i <;> fin_cases r <;>
    norm_num [permutationTable,sixPermutation,Equiv.swap_apply_def,Equiv.Perm.mul_apply,Fin.ext_iff]

theorem permutation_sign_correct (i : Fin 6) :
    (((sixPermutation i).sign:ℤ):ℚ) = permutationSign i := by
  fin_cases i <;> norm_num [permutationSign,sixPermutation,Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap,Fin.ext_iff]

def tensorTerm (a b : ℚ) (s₁ s₂ s₃ s₄ : Fin 6) : ℚ :=
  permutationSign s₁*permutationSign s₂*permutationSign s₃*permutationSign s₄*
    ∏ r : Fin 3, tensorCoefficient a b
      (permutationTable s₁ r) (permutationTable s₂ r) (permutationTable s₃ r) (permutationTable s₄ r)

def subTensor (a b : ℚ) (s₁ s₂ : Fin 6) : ℚ := ∑ s₃, ∑ s₄, tensorTerm a b s₁ s₂ s₃ s₄

def partialTensor (a b : ℚ) (s₁ : Fin 6) : ℚ := ∑ s₂, subTensor a b s₁ s₂

def tensorContraction (a b : ℚ) : ℚ := 2*∑ s₁, partialTensor a b s₁

theorem sum_fin_six (f : Fin 6 → ℚ) :
    (∑ i,f i) = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl

set_option maxRecDepth 4000
set_option maxHeartbeats 0

def tensorTable_0_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 0,2 => (1/16)*a*b
  | 2,0 => (1/16)*a*b
  | 2,2 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | _,_ => 0

theorem tensor_term_0_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 0 k l = tensorTable_0_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_0 (a b : ℚ) : subTensor a b 0 0 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_0_0]
  norm_num [sum_fin_six,tensorTable_0_0]
  <;> ring

def tensorTable_0_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_0_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 1 k l = tensorTable_0_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_1 (a b : ℚ) : subTensor a b 0 1 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_0_1]
  norm_num [sum_fin_six,tensorTable_0_1]
  <;> ring

def tensorTable_0_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 0,0 => (1/16)*a*b
  | 0,2 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 2,0 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 2,2 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_0_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 2 k l = tensorTable_0_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_2 (a b : ℚ) : subTensor a b 0 2 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_0_2]
  norm_num [sum_fin_six,tensorTable_0_2]
  <;> ring

def tensorTable_0_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_0_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 3 k l = tensorTable_0_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_3 (a b : ℚ) : subTensor a b 0 3 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_0_3]
  norm_num [sum_fin_six,tensorTable_0_3]
  <;> ring

def tensorTable_0_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_0_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 4 k l = tensorTable_0_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_4 (a b : ℚ) : subTensor a b 0 4 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_0_4]
  norm_num [sum_fin_six,tensorTable_0_4]
  <;> ring

def tensorTable_0_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_0_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 0 5 k l = tensorTable_0_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_0_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_0_5 (a b : ℚ) : subTensor a b 0 5 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_0_5]
  norm_num [sum_fin_six,tensorTable_0_5]
  <;> ring

def tensorTable_1_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_1_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 0 k l = tensorTable_1_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_0 (a b : ℚ) : subTensor a b 1 0 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_1_0]
  norm_num [sum_fin_six,tensorTable_1_0]
  <;> ring

def tensorTable_1_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 1,3 => (1/16)*a*b
  | 3,1 => (1/16)*a*b
  | 3,3 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | _,_ => 0

theorem tensor_term_1_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 1 k l = tensorTable_1_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_1 (a b : ℚ) : subTensor a b 1 1 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_1_1]
  norm_num [sum_fin_six,tensorTable_1_1]
  <;> ring

def tensorTable_1_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_1_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 2 k l = tensorTable_1_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_2 (a b : ℚ) : subTensor a b 1 2 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_1_2]
  norm_num [sum_fin_six,tensorTable_1_2]
  <;> ring

def tensorTable_1_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 1,1 => (1/16)*a*b
  | 1,3 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 3,1 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 3,3 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_1_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 3 k l = tensorTable_1_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_3 (a b : ℚ) : subTensor a b 1 3 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_1_3]
  norm_num [sum_fin_six,tensorTable_1_3]
  <;> ring

def tensorTable_1_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_1_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 4 k l = tensorTable_1_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_4 (a b : ℚ) : subTensor a b 1 4 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_1_4]
  norm_num [sum_fin_six,tensorTable_1_4]
  <;> ring

def tensorTable_1_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_1_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 1 5 k l = tensorTable_1_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_1_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_1_5 (a b : ℚ) : subTensor a b 1 5 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_1_5]
  norm_num [sum_fin_six,tensorTable_1_5]
  <;> ring

def tensorTable_2_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 0,0 => (1/16)*a*b
  | 0,2 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 2,0 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 2,2 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_2_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 0 k l = tensorTable_2_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_0 (a b : ℚ) : subTensor a b 2 0 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_2_0]
  norm_num [sum_fin_six,tensorTable_2_0]
  <;> ring

def tensorTable_2_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_2_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 1 k l = tensorTable_2_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_1 (a b : ℚ) : subTensor a b 2 1 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_2_1]
  norm_num [sum_fin_six,tensorTable_2_1]
  <;> ring

def tensorTable_2_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 0,0 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 0,2 => (1/16)*a*b
  | 2,0 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_2_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 2 k l = tensorTable_2_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_2 (a b : ℚ) : subTensor a b 2 2 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_2_2]
  norm_num [sum_fin_six,tensorTable_2_2]
  <;> ring

def tensorTable_2_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_2_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 3 k l = tensorTable_2_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_3 (a b : ℚ) : subTensor a b 2 3 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_2_3]
  norm_num [sum_fin_six,tensorTable_2_3]
  <;> ring

def tensorTable_2_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_2_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 4 k l = tensorTable_2_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_4 (a b : ℚ) : subTensor a b 2 4 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_2_4]
  norm_num [sum_fin_six,tensorTable_2_4]
  <;> ring

def tensorTable_2_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_2_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 2 5 k l = tensorTable_2_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_2_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_2_5 (a b : ℚ) : subTensor a b 2 5 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_2_5]
  norm_num [sum_fin_six,tensorTable_2_5]
  <;> ring

def tensorTable_3_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_3_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 0 k l = tensorTable_3_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_0 (a b : ℚ) : subTensor a b 3 0 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_3_0]
  norm_num [sum_fin_six,tensorTable_3_0]
  <;> ring

def tensorTable_3_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 1,1 => (1/16)*a*b
  | 1,3 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 3,1 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 3,3 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_3_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 1 k l = tensorTable_3_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_1 (a b : ℚ) : subTensor a b 3 1 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_3_1]
  norm_num [sum_fin_six,tensorTable_3_1]
  <;> ring

def tensorTable_3_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_3_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 2 k l = tensorTable_3_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_2 (a b : ℚ) : subTensor a b 3 2 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_3_2]
  norm_num [sum_fin_six,tensorTable_3_2]
  <;> ring

def tensorTable_3_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 1,1 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 1,3 => (1/16)*a*b
  | 3,1 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_3_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 3 k l = tensorTable_3_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_3 (a b : ℚ) : subTensor a b 3 3 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_3_3]
  norm_num [sum_fin_six,tensorTable_3_3]
  <;> ring

def tensorTable_3_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_3_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 4 k l = tensorTable_3_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_4 (a b : ℚ) : subTensor a b 3 4 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_3_4]
  norm_num [sum_fin_six,tensorTable_3_4]
  <;> ring

def tensorTable_3_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_3_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 3 5 k l = tensorTable_3_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_3_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_3_5 (a b : ℚ) : subTensor a b 3 5 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_3_5]
  norm_num [sum_fin_six,tensorTable_3_5]
  <;> ring

def tensorTable_4_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_4_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 0 k l = tensorTable_4_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_0 (a b : ℚ) : subTensor a b 4 0 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_4_0]
  norm_num [sum_fin_six,tensorTable_4_0]
  <;> ring

def tensorTable_4_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_4_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 1 k l = tensorTable_4_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_1 (a b : ℚ) : subTensor a b 4 1 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_4_1]
  norm_num [sum_fin_six,tensorTable_4_1]
  <;> ring

def tensorTable_4_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_4_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 2 k l = tensorTable_4_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_2 (a b : ℚ) : subTensor a b 4 2 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_4_2]
  norm_num [sum_fin_six,tensorTable_4_2]
  <;> ring

def tensorTable_4_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_4_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 3 k l = tensorTable_4_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_3 (a b : ℚ) : subTensor a b 4 3 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_4_3]
  norm_num [sum_fin_six,tensorTable_4_3]
  <;> ring

def tensorTable_4_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 4,5 => (1/16)*a*b
  | 5,4 => (1/16)*a*b
  | 5,5 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | _,_ => 0

theorem tensor_term_4_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 4 k l = tensorTable_4_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_4 (a b : ℚ) : subTensor a b 4 4 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_4_4]
  norm_num [sum_fin_six,tensorTable_4_4]
  <;> ring

def tensorTable_4_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 4,4 => (1/16)*a*b
  | 4,5 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 5,4 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 5,5 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_4_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 4 5 k l = tensorTable_4_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_4_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_4_5 (a b : ℚ) : subTensor a b 4 5 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_4_5]
  norm_num [sum_fin_six,tensorTable_4_5]
  <;> ring

def tensorTable_5_0 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_5_0 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 0 k l = tensorTable_5_0 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_0,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_0 (a b : ℚ) : subTensor a b 5 0 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_5_0]
  norm_num [sum_fin_six,tensorTable_5_0]
  <;> ring

def tensorTable_5_1 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_5_1 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 1 k l = tensorTable_5_1 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_1,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_1 (a b : ℚ) : subTensor a b 5 1 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_5_1]
  norm_num [sum_fin_six,tensorTable_5_1]
  <;> ring

def tensorTable_5_2 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_5_2 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 2 k l = tensorTable_5_2 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_2,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_2 (a b : ℚ) : subTensor a b 5 2 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_5_2]
  norm_num [sum_fin_six,tensorTable_5_2]
  <;> ring

def tensorTable_5_3 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | _,_ => 0

theorem tensor_term_5_3 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 3 k l = tensorTable_5_3 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_3,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_3 (a b : ℚ) : subTensor a b 5 3 = 0 := by
  unfold subTensor
  simp_rw [tensor_term_5_3]
  norm_num [sum_fin_six,tensorTable_5_3]
  <;> ring

def tensorTable_5_4 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 4,4 => (1/16)*a*b
  | 4,5 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 5,4 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 5,5 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_5_4 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 4 k l = tensorTable_5_4 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_4,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_4 (a b : ℚ) : subTensor a b 5 4 = (1/18)*b^2 + (1/72)*a*b + (1/18)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_5_4]
  norm_num [sum_fin_six,tensorTable_5_4]
  <;> ring

def tensorTable_5_5 (a b : ℚ) (k l : Fin 6) : ℚ :=
  match k.val,l.val with
  | 4,4 => (1/36)*b^2 + (-1/18)*a*b + (1/36)*a^2
  | 4,5 => (1/16)*a*b
  | 5,4 => (1/16)*a*b
  | _,_ => 0

theorem tensor_term_5_5 (a b : ℚ) (k l : Fin 6) :
    tensorTerm a b 5 5 k l = tensorTable_5_5 a b k l := by
  fin_cases k <;> fin_cases l <;>
    norm_num [tensorTerm,tensorTable_5_5,tensorCoefficient,permutationTable,permutationSign,
      Fin.prod_univ_three,Fin.ext_iff,Matrix.cons_val_two] <;> ring

theorem sub_tensor_5_5 (a b : ℚ) : subTensor a b 5 5 = (1/36)*b^2 + (5/72)*a*b + (1/36)*a^2 := by
  unfold subTensor
  simp_rw [tensor_term_5_5]
  norm_num [sum_fin_six,tensorTable_5_5]
  <;> ring
theorem partial_tensor_0 (a b : ℚ) : partialTensor a b 0 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_0_0,sub_tensor_0_1,sub_tensor_0_2,sub_tensor_0_3,sub_tensor_0_4,sub_tensor_0_5,branchI]
  ring

theorem partial_tensor_1 (a b : ℚ) : partialTensor a b 1 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_1_0,sub_tensor_1_1,sub_tensor_1_2,sub_tensor_1_3,sub_tensor_1_4,sub_tensor_1_5,branchI]
  ring

theorem partial_tensor_2 (a b : ℚ) : partialTensor a b 2 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_2_0,sub_tensor_2_1,sub_tensor_2_2,sub_tensor_2_3,sub_tensor_2_4,sub_tensor_2_5,branchI]
  ring

theorem partial_tensor_3 (a b : ℚ) : partialTensor a b 3 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_3_0,sub_tensor_3_1,sub_tensor_3_2,sub_tensor_3_3,sub_tensor_3_4,sub_tensor_3_5,branchI]
  ring

theorem partial_tensor_4 (a b : ℚ) : partialTensor a b 4 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_4_0,sub_tensor_4_1,sub_tensor_4_2,sub_tensor_4_3,sub_tensor_4_4,sub_tensor_4_5,branchI]
  ring

theorem partial_tensor_5 (a b : ℚ) : partialTensor a b 5 = branchI a b/12 := by
  norm_num [partialTensor,sum_fin_six,sub_tensor_5_0,sub_tensor_5_1,sub_tensor_5_2,sub_tensor_5_3,sub_tensor_5_4,sub_tensor_5_5,branchI]
  ring

theorem partial_tensor (a b : ℚ) (s : Fin 6) : partialTensor a b s = branchI a b/12 := by
  fin_cases s <;> first | exact partial_tensor_0 a b | exact partial_tensor_1 a b |
    exact partial_tensor_2 a b | exact partial_tensor_3 a b | exact partial_tensor_4 a b |
    exact partial_tensor_5 a b

theorem tensor_restriction (a b : ℚ) : tensorContraction a b = branchI a b := by
  simp only [tensorContraction,partial_tensor,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring
end ArithCoh.Parshin.Ramification
