import RequestProject.Parshin.PrymCorrelatedPacket.ActualBridge

/-! Actual arithmetic comparison lines for the induced-kernel route.
All lattices are nonzero fractional ideals. These constructions measure a
comparison; they do not identify arbitrary supplied lines with geometric
Quillen determinants or assert that a comparison is bounded. -/
set_option autoImplicit false
noncomputable section
open NumberField
namespace ArithCoh.Parshin.PrymOneNodeComparison
open MetrizedFractionalLine PrymAdelicPacket PrymCorrelatedPacket
variable {K : Type*} [Field K] [NumberField K]

/-- Integral scale of the full source/target determinant budget. -/
def inducedModel (F E : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (F.tensorPower 756).tensor (E.dual.tensorPower 24)

/-- Keeps analytic torsion, H1 and lattice discrepancy instead of assuming
an isometry between the corrected determinant and its induced model. -/
def correctedDiscrepancy (C F E : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  C.tensor (inducedModel F E).dual

/-- Exact-sequence discrepancy, including any unsaturated integral lattice. -/
def sequenceDiscrepancy (E H Q : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  E.tensor (H.tensor Q).dual

def quotientDiscrepancy (F Q : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  F.tensor Q.dual

theorem correctedDiscrepancy_degree (C F E : MetrizedFractionalLine K) :
    (correctedDiscrepancy C F E).degree = C.degree-756*F.degree+24*E.degree := by
  simp only [correctedDiscrepancy, inducedModel, tensor_degree, dual_degree,
    tensorPower_degree, Nat.cast_ofNat]
  ring

theorem sequenceDiscrepancy_degree (E H Q : MetrizedFractionalLine K) :
    (sequenceDiscrepancy E H Q).degree = E.degree-H.degree-Q.degree := by
  simp only [sequenceDiscrepancy, tensor_degree, dual_degree]; ring

theorem quotientDiscrepancy_degree (F Q : MetrizedFractionalLine K) :
    (quotientDiscrepancy F Q).degree = F.degree-Q.degree := by
  simp only [quotientDiscrepancy, tensor_degree, dual_degree]; ring

/-- The complete arithmetic cost with the induced kernel separated. No
surjectivity, saturation, Quillen isometry or favorable sign is postulated. -/
theorem complete_kernel_degree (C F E H Q : MetrizedFractionalLine K) :
    C.degree/756 = (61/63:ℝ)*F.degree-(2/63:ℝ)*H.degree +
      (2/63:ℝ)*((quotientDiscrepancy F Q).degree-
        (sequenceDiscrepancy E H Q).degree) +
      (correctedDiscrepancy C F E).degree/756 := by
  rw [correctedDiscrepancy_degree, sequenceDiscrepancy_degree, quotientDiscrepancy_degree]
  ring

/-- A true simultaneous generic-basis change preserves the entire comparison
in arithmetic degree. In particular a common factor t^24 is not a saving. -/
theorem simultaneous_reframe_degree (C F E H Q : MetrizedFractionalLine K)
    (c : K) (hc : c ≠ 0) :
    (correctedDiscrepancy C F (E.reframe c hc)).degree =
      (correctedDiscrepancy C F E).degree ∧
    (sequenceDiscrepancy (E.reframe c hc) (H.reframe c hc) Q).degree =
      (sequenceDiscrepancy E H Q).degree := by
  simp only [correctedDiscrepancy_degree, sequenceDiscrepancy_degree, reframe_degree]
  exact ⟨trivial,trivial⟩

/-- Relates the *constructed* comparison line to the existing individual
Quillen/L2/H1 comparisons. Every correction is retained; the comparison's
vanishing or sign is not a premise or a conclusion. -/
theorem discrepancy_full_remainder
    (F E target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (τ t e sym : Fin 63 → ℝ) (τ₂ t₂ e₂ d κ cE cF : ℝ)
    (hConstant : constant.degree = κ*d)
    (he : ∀ i, e i = (roots i).degree+t i-τ i)
    (he₂ : e₂ = target.degree+t₂-τ₂)
    (hsym : ∀ i, sym i = 3*e i+(d/2)*Real.log 2)
    (hsource : E.degree = (∑ i, sym i)+cE)
    (htarget : F.degree = e₂+cF) :
    (correctedDiscrepancy
      (correctedLine target roots vertical constant errorTarget errorRoots) F E).degree =
      -63*(PrymTorsionBudget.fullPacketRemainder (fun i => (vertical i).degree) τ κ d τ₂ +
        PrymTorsionBudget.averagedRRError (fun i => (errorRoots i).degree) errorTarget.degree +
        12*PrymTorsionBudget.cohomologicalBudgetCorrection t t₂ cE cF) := by
  have h := actual_direct_image_remainder_cancellation target roots vertical constant
    errorTarget errorRoots τ t e sym τ₂ t₂ e₂ d κ cE cF E.degree F.degree
    hConstant he he₂ hsym hsource htarget
  rw [correctedDiscrepancy_degree]
  linarith
end ArithCoh.Parshin.PrymOneNodeComparison
