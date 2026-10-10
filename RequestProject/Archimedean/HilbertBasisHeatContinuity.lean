module

public import RequestProject.Archimedean.HilbertBasisDiagonalHeat
public import RequestProject.Archimedean.L2DiagonalContinuity

/-! New reconstruction, 2026-10-09; requires fresh Lean validation.
Strong heat continuity, including the actual initial value, follows from
the constructed coordinate multiplier and dominated square-sum convergence. -/

@[expose] public noncomputable section

open scoped Topology NNReal

namespace ArithCoh.Archimedean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : HilbertBasis ι ℂ E) (eigenvalue : ι → ℝ) (hEigenvalue : ∀ i, 0 ≤ eigenvalue i)

theorem hilbertBasisDiagonalHeat_continuous (f : E) :
    Continuous (fun t : ℝ≥0 => hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t f) := by
  have hc := continuous_l2DiagonalOperator_apply
    (fun (t : ℝ≥0) i => (Real.exp (-(t : ℝ) * eigenvalue i) : ℂ)) zero_le_one
    (hilbertBasisHeatMultiplier_norm_le eigenvalue hEigenvalue)
    (fun i => by fun_prop) (b.repr f)
  exact b.repr.symm.continuous.comp hc

theorem hilbertBasisDiagonalHeat_initial (f : E) :
    Filter.Tendsto (fun t : ℝ≥0 => hilbertBasisDiagonalHeat b eigenvalue hEigenvalue t f) (𝓝 0) (𝓝 f) := by
  simpa only [hilbertBasisDiagonalHeat_zero, ContinuousLinearMap.id_apply] using
    (hilbertBasisDiagonalHeat_continuous b eigenvalue hEigenvalue f).tendsto 0

end ArithCoh.Archimedean
