import RequestProject.Parshin.ThicknessErratum.Ledger

namespace ArithCoh.Parshin.ThicknessErratum

/-- Finite term only: no archimedean or other-place terms are included. -/
noncomputable def finiteReducedTerm (I D R : ℝ) : ℝ := 4/3*I-8/3*D+3*(D-R)

theorem finiteReducedTerm_simplified (I D R : ℝ) :
    finiteReducedTerm I D R=4/3*I+D/3-3*R := by
  unfold finiteReducedTerm; ring

/-- The same threshold applies to any uniform node collection, not just K4. -/
theorem uniform_nodes_term (nodes k weight : ℝ) :
    finiteReducedTerm 0 (nodes*k*weight) (nodes*weight)=nodes*(k/3-3)*weight := by
  unfold finiteReducedTerm; ring

theorem k4_boundaries (k : ℕ) (weight : ℝ) :
    D_thick (fun _ : Fin 6 => k) (fun _ => weight)=6*k*weight ∧
    R_contracted (fun _ : Fin 6 => weight)=6*weight := by
  simp [D_thick,R_contracted]; ring

theorem k4_reduced_term (k weight : ℝ) :
    finiteReducedTerm 0 (6*k*weight) (6*weight)=(2*k-18)*weight := by
  unfold finiteReducedTerm; ring

theorem k4_thick_term (k weight : ℝ) : -8/3*(6*k*weight)=-16*k*weight := by ring

theorem k4_positive_iff (k weight : ℝ) (hw : 0 < weight) :
    0 < finiteReducedTerm 0 (6*k*weight) (6*weight) ↔ 9 < k := by
  rw [k4_reduced_term, mul_pos_iff_of_pos_right hw]; constructor <;> intro h <;> linarith

theorem k4_unbounded (weight bound : ℝ) (hw : 0 < weight) :
    ∃ k : ℕ, bound < finiteReducedTerm 0 (6*k*weight) (6*weight) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((bound/weight+18)/2)
  refine ⟨k,?_⟩
  rw [k4_reduced_term]
  have hh : bound/weight < 2*(k:ℝ)-18 := by linarith
  exact (div_lt_iff₀ hw).mp hh

/-- A positive local term is compatible with zero total after other-place corrections. -/
theorem local_positive_not_global (localTerm : ℝ) :
    localTerm+(-localTerm)=0 := by ring

/-- Without bounds on the remaining global terms, a fixed local term admits either sign. -/
theorem local_term_does_not_determine_sign (localTerm : ℝ) :
    ∃ negativeRest positiveRest : ℝ,
      localTerm+negativeRest < 0 ∧ 0 < localTerm+positiveRest := by
  refine ⟨-localTerm-1,-localTerm+1,?_⟩
  constructor <;> linarith

end ArithCoh.Parshin.ThicknessErratum
