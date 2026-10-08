import RequestProject.Parshin.PrymOneNodeBosonization.ActualCost
import RequestProject.Parshin.PrymOneNodeComparison.LocalCost

/-! Compose the new individual-comparison producer with the previously
constructed induced-kernel comparison. No residual slope is assumed. -/
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology
namespace ArithCoh.Parshin.PrymOneNodeBosonization
open MetrizedFractionalLine PrymCorrelatedPacket
open PrymArakelovSeparating PrymSeparatingRR
variable {K : Type*} [Field K] [NumberField K]

theorem induced_kernel_corrected_residual {X : Type*} {l : Filter X}
    (L hodge delta base : X → ℝ) (genusConstant : ℝ)
    (target constant errorTarget F E H Q : X → MetrizedFractionalLine K)
    (roots vertical errorRoots : X → Fin 63 → MetrizedFractionalLine K)
    (w : InfinitePlace K)
    (hHodge : LogExpansion l L hodge 0 (1/2))
    (hDelta : LogExpansion l L delta (11/9) (-6))
    (hBase : ∀ᶠ x in l, 12*base x=12*hodge x+delta x+genusConstant)
    (hConstant : LogExpansion l L (fun x => (constant x).logMetric w) 0 0)
    (hRoot : ∀ᶠ x in l, ∀ i, 12*(roots x i).logMetric w =
      12*base x+6*(vertical x i).logMetric w+(errorRoots x i).logMetric w)
    (hTarget : ∀ᶠ x in l, 12*(target x).logMetric w =
      156*base x-12*L x+(errorTarget x).logMetric w)
    (hKernel : LogExpansion l L (fun x => (H x).logMetric w) 0 44) :
    LogExpansion l L (fun x => PrymOneNodeComparison.residualCost
      (correctedLine (target x) (roots x) (vertical x) (constant x)
        (errorTarget x) (errorRoots x)) (F x) (E x) (H x) (Q x) w)
      (31/108) (-(88/63)) := by
  have hc := actual_one_node_corrected_profile L hodge delta base genusConstant
    target constant errorTarget roots vertical errorRoots w
    hHodge hDelta hBase hConstant hRoot hTarget
  have hs := logExpansion_sub hc (logExpansion_smul hKernel (2/63))
  norm_num at hs
  apply expansion_congr hs
  apply Eventually.of_forall
  intro x
  have he := PrymOneNodeComparison.complete_local_cost
    (correctedLine (target x) (roots x) (vertical x) (constant x)
      (errorTarget x) (errorRoots x)) (F x) (E x) (H x) (Q x) w
  change correctedNormCost (target x) (roots x) (vertical x) (constant x)
    (errorTarget x) (errorRoots x) w - (2/63)*(H x).logMetric w = _
  simpa only [correctedNormCost, PrymOneNodeComparison.localCost] using
    (show PrymOneNodeComparison.localCost
      (correctedLine (target x) (roots x) (vertical x) (constant x)
        (errorTarget x) (errorRoots x)) w-(2/63)*(H x).logMetric w =
      PrymOneNodeComparison.residualCost
      (correctedLine (target x) (roots x) (vertical x) (constant x)
        (errorTarget x) (errorRoots x)) (F x) (E x) (H x) (Q x) w by linarith [he])
end ArithCoh.Parshin.PrymOneNodeBosonization
