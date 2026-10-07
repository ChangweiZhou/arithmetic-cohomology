import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine
import RequestProject.Parshin.PrymCorrelatedPacket.CorrelatedLedger
import RequestProject.Parshin.PrymCorrelatedPacket.PetriTarget
import RequestProject.Parshin.PrymAdelicPacket.RRBridge

/-!
The actual corrected tensor line realizes the complete correlated budget.
Analytic changes are actual metric shifts of the supplied fractional ideals.
The direct-image variant consumes the individual metric/lattice comparisons,
including H1 torsion and source/target discrepancies. It does not construct
those geometric comparisons or their associated RR identities.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymCorrelatedPacket

variable {K : Type*} [Field K] [NumberField K]
open PrymAdelicPacket

/-- The degree of the genuine corrected line equals the entire metric-corrected
packet minus its full RR remainder. It is not a separately assumed ledger. -/
theorem actual_metric_remainder_cancellation
    (target : MetrizedFractionalLine K) (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (a₂ : InfinitePlace K → ℝ) (a : Fin 63 → InfinitePlace K → ℝ) (κ : ℝ)
    (hConstant : constant.degree = κ*(∑ w : InfinitePlace K, (w.mult:ℝ))) :
    (correctedLine target roots vertical constant errorTarget errorRoots).degree/756 =
      (symmetricPacket (metricShift target a₂) (fun i => metricShift (roots i) (a i))).degree/63 -
        (PrymTorsionBudget.fullPacketRemainder (fun i => (vertical i).degree)
          (fun i => integratedMetricChange (a i)) κ
          (∑ w : InfinitePlace K, (w.mult:ℝ)) (integratedMetricChange a₂) +
          PrymTorsionBudget.averagedRRError (fun i => (errorRoots i).degree) errorTarget.degree)/12 := by
  rw [actual_packet_metric_ledger, full_remainder_cancellation,
    correctedLine_normalized_degree, correctedQuillenBudget_63, hConstant]
  norm_num [PrymTorsionBudget.averagedRRError]
  ring

/-- Full direct-image comparison: finite H1 torsion and every source/target
comparison cancel only because their corresponding term is retained in Rtot. -/
theorem actual_direct_image_remainder_cancellation
    (targetLine : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K)
    (τ t e sym : Fin 63 → ℝ) (τ₂ t₂ e₂ d κ cE cF source target : ℝ)
    (hConstant : constant.degree = κ*d)
    (he : ∀ i, e i = (roots i).degree+t i-τ i)
    (he₂ : e₂ = targetLine.degree+t₂-τ₂)
    (hsym : ∀ i, sym i = 3*e i+(d/2)*Real.log 2)
    (hsource : source = (∑ i, sym i)+cE)
    (htarget : target = e₂+cF) :
    (correctedLine targetLine roots vertical constant errorTarget errorRoots).degree/756 =
      target-(2/63:ℝ)*source -
        (PrymTorsionBudget.fullPacketRemainder (fun i => (vertical i).degree) τ κ d τ₂ +
          PrymTorsionBudget.averagedRRError (fun i => (errorRoots i).degree) errorTarget.degree +
          12*PrymTorsionBudget.cohomologicalBudgetCorrection t t₂ cE cF)/12 := by
  have hc := direct_image_remainder_cancellation (by norm_num : 0 < Fintype.card (Fin 63))
    (fun i => (roots i).degree) (fun i => (vertical i).degree) τ t
    (fun i => (errorRoots i).degree) e sym targetLine.degree τ₂ t₂ e₂ d κ
    errorTarget.degree cE cF source target he he₂ hsym hsource htarget
  norm_num [Fintype.card_fin] at hc
  rw [hc, correctedLine_normalized_degree, correctedQuillenBudget_63, hConstant]
  norm_num [PrymTorsionBudget.averagedRRError]
  ring

/-- Individual arithmetic RR equalities turn the integral tensor upper bound
into the original height target, with no additional independent torsion wall. -/
theorem actual_corrected_height_iff
    (target : MetrizedFractionalLine K) (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K) (W D H : ℝ)
    (h₂ : 12*target.degree = 13*W+D+constant.degree+errorTarget.degree)
    (hroot : ∀ i, 12*(roots i).degree =
      W+D+6*(vertical i).degree+constant.degree+(errorRoots i).degree) :
    W ≤ 3*D+H ↔
      (correctedLine target roots vertical constant errorTarget errorRoots).degree ≤
        1008*D+441*H := by
  exact integral_height_iff _ W D H
    (correctedLine_RR_degree target roots vertical constant errorTarget errorRoots W D h₂ hroot)

end ArithCoh.Parshin.PrymCorrelatedPacket
