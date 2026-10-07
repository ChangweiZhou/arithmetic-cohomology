import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Parshin.PrymTorsionBudget.FullPacket
import RequestProject.Parshin.PrymTorsionBudget.OneSided

/-!
# Specialized RR consumer on actual metrized packet lines

Quillen lines are actual fractional ideals with metrics. Chosen log-metric
changes construct the comparison lines without replacing their lattices.
Individual RR identities remain explicit standard geometric inputs; no
arithmetic RR, geometric metric, or one-sided packet inequality is produced.
The final height consumer retains the necessary lower bound on the remainder.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymAdelicPacket

variable {K : Type*} [Field K] [NumberField K]

/-- Integrated change of log metric with the actual real/complex place weights. -/
def integratedMetricChange (a : InfinitePlace K → ℝ) : ℝ :=
  ∑ w, (w.mult:ℝ)*a w

theorem actual_metric_change (L : MetrizedFractionalLine K)
    (a : InfinitePlace K → ℝ) :
    L.degree - (metricShift L a).degree = integratedMetricChange a := by
  rw [metricShift_degree]
  unfold integratedMetricChange
  ring

/-- The L² comparison packet is constructed by changing each actual metric;
its normalized degree equals the existing full-packet torsion ledger. -/
theorem actual_packet_metric_ledger
    (target : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K)
    (targetChange : InfinitePlace K → ℝ)
    (rootChange : Fin 63 → InfinitePlace K → ℝ) :
    (symmetricPacket (metricShift target targetChange)
      (fun i => metricShift (roots i) (rootChange i))).degree / 63 =
      PrymTorsionBudget.fullPacketBudget (fun i => (roots i).degree)
        (fun i => integratedMetricChange (rootChange i)) target.degree
        (integratedMetricChange targetChange)
        (∑ w : InfinitePlace K, (w.mult:ℝ)) := by
  rw [symmetricPacket_normalized_degree_63, metricShift_degree]
  simp_rw [metricShift_degree, Finset.sum_sub_distrib]
  rw [PrymTorsionBudget.full_packet_budget_63]
  unfold integratedMetricChange
  ring

/-- Actual degree version of the specialized RR consumer. Every coefficient
line's RR equality is supplied individually, with its own error term. -/
theorem actual_packet_RR
    (target : MetrizedFractionalLine K) (roots : Fin 63 → MetrizedFractionalLine K)
    (targetChange : InfinitePlace K → ℝ)
    (rootChange : Fin 63 → InfinitePlace K → ℝ)
    (V error : Fin 63 → ℝ) (W D κ targetError : ℝ)
    (h₂ : 12*target.degree = 13*W+D+κ*(∑ w : InfinitePlace K, (w.mult:ℝ))+targetError)
    (hroot : ∀ i, 12*(roots i).degree =
      W+D+6*V i+κ*(∑ w : InfinitePlace K, (w.mult:ℝ))+error i) :
    12*((symmetricPacket (metricShift target targetChange)
      (fun i => metricShift (roots i) (rootChange i))).degree / 63) =
      7*W-5*D +
        PrymTorsionBudget.fullPacketRemainder V
          (fun i => integratedMetricChange (rootChange i)) κ
          (∑ w : InfinitePlace K, (w.mult:ℝ)) (integratedMetricChange targetChange) +
        PrymTorsionBudget.averagedRRError error targetError := by
  rw [actual_packet_metric_ledger]
  exact PrymTorsionBudget.full_packet_RR_with_error (by norm_num)
    (fun i => (roots i).degree) V (fun i => integratedMetricChange (rootChange i))
    error target.degree W D κ (∑ w : InfinitePlace K, (w.mult:ℝ))
    (integratedMetricChange targetChange) targetError h₂ hroot

/-- Even after constructing the packet line, its upper degree bound must be
paired with a LOWER remainder estimate before deducing the BMY coefficient. -/
theorem actual_height_consumer (packet : MetrizedFractionalLine K)
    (W D R H r : ℝ)
    (hRR : 12*(packet.degree/63) = 7*W-5*D+R)
    (hpacket : packet.degree ≤ 84*D+63*H)
    (hremainder : r ≤ R) :
    W ≤ 3*D+(12*H-r)/7 := by
  have hbudget : packet.degree/63 ≤ (4/3:ℝ)*D+H := by linarith
  linarith

/-- The exact corrected budget; changing the primary object does not remove
or reverse the sign of the RR remainder. -/
theorem actual_height_iff (packet : MetrizedFractionalLine K) (W D R H : ℝ)
    (hRR : 12*(packet.degree/63) = 7*W-5*D+R) :
    W ≤ 3*D+H ↔ packet.degree/63-R/12 ≤ (4/3:ℝ)*D+(7/12:ℝ)*H := by
  constructor <;> intro h <;> linarith

end ArithCoh.Parshin.PrymAdelicPacket
