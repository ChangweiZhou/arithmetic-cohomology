import RequestProject.Parshin.PrymOneNodeComparison.DeterminantBridge

/-! Exact passage to the existing corrected Petri section cost. Neither the
Petri discrepancy nor the kernel/Quillen discrepancy is discarded. -/
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArithCoh.Parshin.PrymOneNodeComparison
open PrymCorrelatedPacket
variable {K : Type*} [Field K] [NumberField K]

def kernelArithmeticCost (C F E H Q : MetrizedFractionalLine K) : ℝ :=
  (61/63:ℝ)*F.degree-(2/63:ℝ)*H.degree +
    (2/63:ℝ)*((quotientDiscrepancy F Q).degree-(sequenceDiscrepancy E H Q).degree) +
    (correctedDiscrepancy C F E).degree/756

theorem kernelArithmeticCost_eq (C F E H Q : MetrizedFractionalLine K) :
    kernelArithmeticCost C F E H Q = C.degree/756 :=
  (complete_kernel_degree C F E H Q).symm

/-- An arithmetic equality, derived from the product formula for an actual
nonzero Petri section and actual comparison lines. Geometric realizations
of the supplied determinant lines and discriminant are still required. -/
theorem corrected_petri_kernel_cost
    (C F E H Q P delta : MetrizedFractionalLine K)
    (s : K) (hs : s ≠ 0) (D₀ D₁ : ℝ) (hDelta : delta.degree = D₀+D₁) :
    combinedPetriCost C P delta s D₁ =
      (9/7:ℝ)*kernelArithmeticCost C F E H Q+(2/7:ℝ)*D₀-(12/7:ℝ)*D₁ := by
  have h := combinedPetriCost_degree C P delta hs D₀ D₁ hDelta
  rw [kernelArithmeticCost_eq]
  linarith
end ArithCoh.Parshin.PrymOneNodeComparison
