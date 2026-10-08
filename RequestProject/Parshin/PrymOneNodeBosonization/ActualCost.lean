import RequestProject.Parshin.PrymOneNodeBosonization.NodeRR
import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine

/-! The node RR producer evaluated on the actual corrected fractional line.
Constants, error-line norms, and all integral lattices are retained. These
inputs are supplied lines, not constructions of geometric cohomology. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Filter Topology
namespace ArithCoh.Parshin.PrymOneNodeBosonization
open MetrizedFractionalLine PrymCorrelatedPacket PrymAdelicPacket
open PrymArakelovSeparating PrymSeparatingRR
variable {K : Type*} [Field K] [NumberField K]

def correctedNormCost (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K) : ℝ :=
  -(correctedLine target roots vertical constant errorTarget errorRoots).logMetric w/756

/-- The scalar cost is the log metric of the existing actual tensor object,
with the universal constant line's contribution kept in the same convention. -/
theorem actual_corrected_cost (target : MetrizedFractionalLine K)
    (roots vertical : Fin 63 → MetrizedFractionalLine K)
    (constant errorTarget : MetrizedFractionalLine K)
    (errorRoots : Fin 63 → MetrizedFractionalLine K) (w : InfinitePlace K) :
    correctedNormCost target roots vertical constant errorTarget errorRoots w =
      nodeCorrectedCost (target.logMetric w) (fun i => (roots i).logMetric w)
        (fun i => (vertical i).logMetric w) (fun i => (errorRoots i).logMetric w)
        (errorTarget.logMetric w)-(5/12:ℝ)*constant.logMetric w := by
  rw [correctedNormCost, correctedLine_logMetric]
  simp only [fractionalPacket, tensor, finiteTensor, dual, tensorPower_logMetric,
    Fintype.card_fin, Nat.cast_ofNat, nodeCorrectedCost]
  simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

/-- Completed local coefficient on the actual fractional corrected line.
The hypotheses are individual comparisons, not the desired final estimate.
The constant-line norm need only be bounded; retained RR errors need not be. -/
theorem actual_one_node_corrected_profile {X : Type*} {l : Filter X}
    (L hodge delta base : X → ℝ) (genusConstant : ℝ)
    (target constant errorTarget : X → MetrizedFractionalLine K)
    (roots vertical errorRoots : X → Fin 63 → MetrizedFractionalLine K)
    (w : InfinitePlace K)
    (hH : LogExpansion l L hodge 0 (1/2))
    (hD : LogExpansion l L delta (11/9) (-6))
    (hBase : ∀ᶠ x in l, 12*base x=12*hodge x+delta x+genusConstant)
    (hC : LogExpansion l L (fun x => (constant x).logMetric w) 0 0)
    (hRoot : ∀ᶠ x in l, ∀ i, 12*(roots x i).logMetric w =
      12*base x+6*(vertical x i).logMetric w+(errorRoots x i).logMetric w)
    (hTarget : ∀ᶠ x in l, 12*(target x).logMetric w =
      156*base x-12*L x+(errorTarget x).logMetric w) :
    LogExpansion l L (fun x => correctedNormCost (target x) (roots x) (vertical x)
      (constant x) (errorTarget x) (errorRoots x) w) (31/108) 0 := by
  have hn := one_node_faltings_rr_pipeline genusConstant hH hD hBase hRoot hTarget
  have hc := logExpansion_sub hn (logExpansion_smul hC (5/12))
  norm_num at hc
  apply expansion_congr hc
  exact Eventually.of_forall (fun x =>
    (actual_corrected_cost (target x) (roots x) (vertical x) (constant x)
      (errorTarget x) (errorRoots x) w).symm)
end ArithCoh.Parshin.PrymOneNodeBosonization
