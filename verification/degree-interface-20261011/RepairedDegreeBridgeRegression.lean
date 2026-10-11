import RequestProject.DRR.ArithmeticDRRIsometry_Lemma5

/-!
Focused checks against the REPAIRED module. This model witness shows only
that the scoped numerical input is consistent and does not hide an
isometry premise. It is not an arithmetic realization or a DRR example.
-/

set_option autoImplicit false
noncomputable section

open ArithCoh.Archimedean ArithCoh.DRR.Isometry

namespace RepairedDegreeBridgeRegression

def unitLine : M5MetrizedLine where
  genNorm := 1
  genNorm_pos := by norm_num

def twoScalarInput : MetrizedDRRInput 0 where
  NC :=
    { a_g := 0
      a0 := 0
      ag_factor := by simp
      c_g := -(4 * Real.log (2 * Real.pi))
      shift_2pi := 4 * Real.log (2 * Real.pi)
      shift_2pi_eq := rfl }
  lamQuillen := unitLine
  lamL2 := unitLine
  anomaly := 0
  anomaly_eq := by simp [m5NormDefect, unitLine]
  rhsArakelov := unitLine
  rhsFaltings := unitLine
  faltingsCorrection := 0
  faltingsCorrection_eq := by simp [m5NormDefect, unitLine]
  faltingsCorrection_cg := by ring
  mu := 2
  mu_ne := by norm_num

theorem twoScalarInput_defect :
    m5NormDefect twoScalarInput.lamL2 twoScalarInput.rhsArakelov
      twoScalarInput.mu = -Real.log 2 := by
  simp [m5NormDefect, twoScalarInput, unitLine]

def twoScalarBridge : IsometryDegreeBridge twoScalarInput where
  lamDegree := -Real.log 2
  rhsDegree := 0
  deg_defect := by rw [twoScalarInput_defect, zero_add]

/-- The repaired input admits a model with nonzero norm defect. -/
theorem scopedBridge_does_not_assume_isometry :
    Nonempty (IsometryDegreeBridge twoScalarInput) ∧
      m5NormDefect twoScalarInput.lamL2 twoScalarInput.rhsArakelov
        twoScalarInput.mu ≠ 0 := by
  refine ⟨⟨twoScalarBridge⟩, ?_⟩
  rw [twoScalarInput_defect]
  exact ne_of_lt (neg_neg_of_pos (Real.log_pos (by norm_num)))

#check @ArithCoh.DRR.Isometry.noether_shape_of_isometry
#print axioms ArithCoh.DRR.Isometry.noether_shape_of_isometry
#print axioms scopedBridge_does_not_assume_isometry

end RepairedDegreeBridgeRegression
