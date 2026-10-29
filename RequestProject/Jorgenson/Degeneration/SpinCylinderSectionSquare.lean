module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderCoverSections

/-! # The spin section tensor square descends to actual coordinate covectors -/

@[expose] public noncomputable section

open scoped TensorProduct

namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem coverSpinPair_periodic (F G : CylinderCoverSections) (r : ℝ) :
    Function.Periodic (fun θ => F r θ * G r θ) 1 := by
  intro θ
  change F r (θ + 1) * G r (θ + 1) = F r θ * G r θ
  rw [(F r).property θ, (G r).property θ, neg_mul_neg]

/-- The tensor product coefficient descends to the genuine quotient cylinder. -/
def spinPairCoefficient (F G : CylinderCoverSections) (r : ℝ) : AddCircle (1 : ℝ) → ℂ :=
  (coverSpinPair_periodic F G r).lift

theorem spinPairCoefficient_coe (F G : CylinderCoverSections) (r θ : ℝ) :
    spinPairCoefficient F G r (θ : AddCircle (1 : ℝ)) = F r θ * G r θ := rfl

/-- Descended values are genuine complex-linear cotangent covectors. -/
def spinPairCovector (F G : CylinderCoverSections) (r : ℝ) (q : AddCircle (1 : ℝ)) :
    ℂ →L[ℂ] ℂ := coordinateCovector (spinPairCoefficient F G r q)

/-- The descended pairing is exactly the original tensor-square cotangent isomorphism in every lift. -/
theorem spinPairCovector_square (F G : CylinderCoverSections) (r θ : ℝ) :
    spinPairCovector F G r (θ : AddCircle (1 : ℝ)) =
      squareEquiv (F r θ ⊗ₜ[ℂ] G r θ) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [spinPairCovector, spinPairCoefficient_coe, coordinateCovector_apply,
    squareEquiv_tmul]

theorem coordinateCovector_norm (c : ℂ) : ‖coordinateCovector c‖ = ‖c‖ := by
  rw [coordinateCovector, norm_smul, ContinuousLinearMap.norm_id, mul_one]

/-- The induced cotangent norm equals the tensor product of the actual spin-frame norms. -/
theorem spinPairCovector_metric (ℓ r θ : ℝ) (F G : CylinderCoverSections) :
    (fermiSpinFrameMetric ℓ r * ‖F r θ‖ ^ 2) *
      (fermiSpinFrameMetric ℓ r * ‖G r θ‖ ^ 2) =
        fermiSpinFrameMetric ℓ r ^ 2 *
          ‖spinPairCovector F G r (θ : AddCircle (1 : ℝ))‖ ^ 2 := by
  rw [spinPairCovector, coordinateCovector_norm, spinPairCoefficient_coe, norm_mul, mul_pow]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
