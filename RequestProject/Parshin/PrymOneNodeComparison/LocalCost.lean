import RequestProject.Parshin.PrymOneNodeComparison.DeterminantBridge
import RequestProject.Parshin.PrymOneNodeRealization.KernelMetric

/-! Local norm comparison with its full, unbounded residual retained.
The functions below are metrics of actual fractional lines. Their geometric
realization as a one-node Quillen family is not provided by this module. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Filter Topology
namespace ArithCoh.Parshin.PrymOneNodeComparison
open MetrizedFractionalLine PrymAdelicPacket PrymArakelovSeparating
variable {K : Type*} [Field K] [NumberField K]

theorem tensorPower_logMetric (F : MetrizedFractionalLine K) (n : ℕ)
    (w : InfinitePlace K) : (F.tensorPower n).logMetric w = (n:ℝ)*F.logMetric w := by
  induction n with
  | zero => simp [tensorPower, unit]
  | succ n ih => simp only [tensorPower, tensor, ih, Nat.cast_add, Nat.cast_one]; ring

theorem correctedDiscrepancy_logMetric (C F E : MetrizedFractionalLine K)
    (w : InfinitePlace K) :
    (correctedDiscrepancy C F E).logMetric w =
      C.logMetric w-756*F.logMetric w+24*E.logMetric w := by
  simp only [correctedDiscrepancy, inducedModel, tensor, dual,
    tensorPower_logMetric, Nat.cast_ofNat]
  ring

/-- Archimedean contribution uses minus log norm, in the same convention
as arithmetic degree. Place multiplicities are restored when summing places. -/
def localCost (C : MetrizedFractionalLine K) (w : InfinitePlace K) : ℝ :=
  -C.logMetric w/756

/-- All finite lattice mass and all infinite-place multiplicities remain.
A single-node archimedean calculation does not bound this finite term. -/
theorem all_place_degree (C : MetrizedFractionalLine K) :
    C.degree/756 = -Real.log (FractionalIdeal.absNorm C.lattice : ℝ)/756 +
      ∑ w : InfinitePlace K, (w.mult:ℝ)*localCost C w := by
  simp only [MetrizedFractionalLine.degree, localCost]
  ring_nf
  rw [Finset.sum_mul]

def residualCost (C F E H Q : MetrizedFractionalLine K) (w : InfinitePlace K) : ℝ :=
  -(61/63:ℝ)*F.logMetric w - (2/63:ℝ)*
    ((quotientDiscrepancy F Q).logMetric w-(sequenceDiscrepancy E H Q).logMetric w) -
    (correctedDiscrepancy C F E).logMetric w/756

/-- In the arithmetic convention the induced kernel enters with a positive
coefficient. It cannot be counted as an independent negative linear saving. -/
theorem complete_local_cost (C F E H Q : MetrizedFractionalLine K)
    (w : InfinitePlace K) :
    localCost C w = (2/63:ℝ)*H.logMetric w + residualCost C F E H Q w := by
  rw [residualCost, correctedDiscrepancy_logMetric]
  simp only [quotientDiscrepancy, sequenceDiscrepancy, tensor, dual, localCost]
  ring

/-- Full linear and logarithmic coefficients, without assuming an upper
bound. Kernel44 contributes +88/63 log L; the linear coefficient is entirely
that of the remaining target/quotient/sequence/Quillen comparison. -/
theorem complete_cost_expansion {X : Type*} {l : Filter X} {L : X → ℝ}
    (C F E H Q : X → MetrizedFractionalLine K) (w : InfinitePlace K) (a b : ℝ)
    (hH : LogExpansion l L (fun x => (H x).logMetric w) 0 44)
    (hR : LogExpansion l L (fun x => residualCost (C x) (F x) (E x) (H x) (Q x) w) a b) :
    LogExpansion l L (fun x => localCost (C x) w) a (b+88/63) := by
  have h := logExpansion_add (logExpansion_smul hH (2/63)) hR
  convert h using 1
  · funext x; exact complete_local_cost (C x) (F x) (E x) (H x) (Q x) w
  · ring
  · ring

theorem complete_cost_slope {X : Type*} {l : Filter X} {L : X → ℝ}
    (C F E H Q : X → MetrizedFractionalLine K) (w : InfinitePlace K) (a b : ℝ)
    (hL : Tendsto L l atTop)
    (hH : LogExpansion l L (fun x => (H x).logMetric w) 0 44)
    (hR : LogExpansion l L (fun x => residualCost (C x) (F x) (E x) (H x) (Q x) w) a b) :
    Tendsto (fun x => localCost (C x) w/L x) l (𝓝 a) :=
  logExpansion_ratio hL (complete_cost_expansion C F E H Q w a b hH hR)

/-- An unfavorable residual slope really makes the full local cost diverge,
rather than being repaired by the sublinear induced kernel estimate. -/
theorem positive_residual_obstruction {X : Type*} {l : Filter X} {L : X → ℝ}
    (C F E H Q : X → MetrizedFractionalLine K) (w : InfinitePlace K) (a b : ℝ)
    (hL : Tendsto L l atTop) (ha : 0<a)
    (hH : LogExpansion l L (fun x => (H x).logMetric w) 0 44)
    (hR : LogExpansion l L (fun x => residualCost (C x) (F x) (E x) (H x) (Q x) w) a b) :
    Tendsto (fun x => localCost (C x) w) l atTop :=
  positive_ratio_tendsto_atTop hL (complete_cost_slope C F E H Q w a b hL hH hR) ha

/-- Genuine metric changes of C leave all induced kernel data unchanged
but alter the complete cost. This is underdetermination of supplied data,
not a counterexample involving a geometrically realized Quillen metric. -/
theorem unconstrained_corrected_metric (C : MetrizedFractionalLine K)
    (w : InfinitePlace K) (s : ℝ) :
    localCost (metricShift C (fun _ => s)) w = localCost C w-s/756 := by
  simp only [localCost, metricShift]; ring

/-- Simultaneous source/kernel metric shifts leave the whole local cost
unchanged: the compensating discrepancy is retained. Reframing additionally
changes the integral lattice and is handled in DeterminantBridge. -/
theorem simultaneous_shift_no_saving (C F E H Q : MetrizedFractionalLine K)
    (w : InfinitePlace K) (s : InfinitePlace K → ℝ) :
    (2/63:ℝ)*(metricShift H s).logMetric w +
      residualCost C F (metricShift E s) (metricShift H s) Q w =
    (2/63:ℝ)*H.logMetric w + residualCost C F E H Q w := by
  rw [← complete_local_cost, ← complete_local_cost]
end ArithCoh.Parshin.PrymOneNodeComparison
