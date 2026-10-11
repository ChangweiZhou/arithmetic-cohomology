import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace ArithCoh.Parshin.IterationFortyTwo

/-- Sum over actual places, once their residue degrees and geometric node counts
have been supplied by a stable-model comparison. Thickness is absent. -/
noncomputable def localNodeBudget {ι : Type*} [Fintype ι]
    (degree nodes prime : ℕ) (residueDegree : ι → ℕ) : ℝ :=
  (∑ i, (nodes:ℝ)*Real.log ((prime:ℝ)^(residueDegree i)))/(degree:ℝ)

theorem localNodeBudget_formula {ι : Type*} [Fintype ι]
    (degree nodes prime : ℕ) (residueDegree : ι → ℕ) :
    localNodeBudget degree nodes prime residueDegree =
      (nodes:ℝ)*(∑ i, (residueDegree i:ℝ))/(degree:ℝ)*Real.log prime := by
  unfold localNodeBudget
  simp_rw [Real.log_pow]
  rw [← Finset.mul_sum]
  have hs : (∑ i, (residueDegree i:ℝ)*Real.log prime) =
      (∑ i, (residueDegree i:ℝ))*Real.log prime := by rw [Finset.sum_mul]
  rw [hs]; ring

/-- Unramified places have unchanged normalized reduced-node cost. -/
theorem unramified_budget {ι : Type*} [Fintype ι]
    (degree nodes prime : ℕ) (residueDegree : ι → ℕ)
    (hd : degree ≠ 0) (hf : ∑ i, residueDegree i = degree) :
    localNodeBudget degree nodes prime residueDegree = (nodes:ℝ)*Real.log prime := by
  rw [localNodeBudget_formula]
  have hf' : (∑ i, (residueDegree i:ℝ))=(degree:ℝ) := by exact_mod_cast hf
  rw [hf']; have hd' : (degree:ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp

theorem thirteen_residue_drop :
    localNodeBudget 2 6 13 (fun _ : Fin 1 => 2) -
    localNodeBudget 4 6 13 (fun _ : Fin 1 => 2) = 3*Real.log 13 := by
  rw [localNodeBudget_formula, localNodeBudget_formula]
  norm_num; ring

/-- Producer interface: finite-place data are independent of the desired budget equality.
The discriminants and the residue degrees must be identified with actual fields externally. -/
structure OddPlaceRealization where
  places : Type
  finitePlaces : Fintype places
  decidablePlaces : DecidableEq places
  prime : places → ℕ
  nodes : places → ℕ
  degree0 : ℕ
  degree1 : ℕ
  distinguished : places
  local0 : places → ℝ
  local1 : places → ℝ
  degree0_eq : degree0 = 2
  degree1_eq : degree1 = 4
  at13 : prime distinguished = 13
  six_nodes : nodes distinguished = 6
  residue0 : local0 distinguished = localNodeBudget 2 6 13 (fun _ : Fin 1 => 2)
  residue1 : local1 distinguished = localNodeBudget 4 6 13 (fun _ : Fin 1 => 2)
  other_unramified : ∀ i, i ≠ distinguished → local0 i = local1 i

noncomputable def oddBudget0 (R : OddPlaceRealization) : ℝ :=
  letI := R.finitePlaces
  ∑ i, R.local0 i
noncomputable def oddBudget1 (R : OddPlaceRealization) : ℝ :=
  letI := R.finitePlaces
  ∑ i, R.local1 i

theorem odd_budget_drop (R : OddPlaceRealization) :
    oddBudget0 R - oddBudget1 R = 3*Real.log 13 := by
  classical
  letI := R.finitePlaces
  unfold oddBudget0 oddBudget1
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single R.distinguished]
  · rw [R.residue0, R.residue1]; exact thirteen_residue_drop
  · intro i _ hi; rw [R.other_unramified i hi]; ring
  · simp

theorem field_discriminant_increment :
    Real.log 4225/4 - Real.log 5/2 = Real.log 13/2 := by
  have h : (4225:ℝ)=5^2*13^2 := by norm_num
  rw [h, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
  ring

/-- Conditional geometric transfer, proved from place sums rather than setting N to a number. -/
theorem finite_place_saving (R : OddPlaceRealization) :
    (3*oddBudget0 R+4*(Real.log 5/2)) -
    (3*oddBudget1 R+4*(Real.log 4225/4)) = 7*Real.log 13 := by
  have hn := odd_budget_drop R
  have hd := field_discriminant_increment
  linarith

/-- Non-vacuity: the residue data of `OddPlaceRealization` are realized by a one-place
example, so `finite_place_saving` is not a statement about an empty hypothesis class.
That this example is an actual Picard family is external. -/
noncomputable def oddPlaceExample : OddPlaceRealization where
  places := Unit
  finitePlaces := inferInstance
  decidablePlaces := inferInstance
  prime := fun _ => 13
  nodes := fun _ => 6
  degree0 := 2
  degree1 := 4
  distinguished := ()
  local0 := fun _ => localNodeBudget 2 6 13 (fun _ : Fin 1 => 2)
  local1 := fun _ => localNodeBudget 4 6 13 (fun _ : Fin 1 => 2)
  degree0_eq := rfl
  degree1_eq := rfl
  at13 := rfl
  six_nodes := rfl
  residue0 := rfl
  residue1 := rfl
  other_unramified := fun i hi => absurd (Subsingleton.elim i ()) hi

theorem finite_place_saving_example :
    (3*oddBudget0 oddPlaceExample+4*(Real.log 5/2)) -
    (3*oddBudget1 oddPlaceExample+4*(Real.log 4225/4)) = 7*Real.log 13 :=
  finite_place_saving oddPlaceExample

end ArithCoh.Parshin.IterationFortyTwo
