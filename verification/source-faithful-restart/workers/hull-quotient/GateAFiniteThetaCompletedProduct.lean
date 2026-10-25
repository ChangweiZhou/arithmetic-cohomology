import GateANativeThetaCompletedIntegers
import GateAFiniteThetaSourceProduct
import GateACuspThetaLimit
import GateAFiniteThetaCuspMap
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
UNVERIFIED limit comparison groundwork in the SAME native Cp valuation integers.
No completed-node evaluation map or its desired analytic value is assumed.
The concrete node map/coordinates remain a separate construction.

Immediate original-node consumer: accepted CuspMap.map_thetaCorrection maps
the original formal correction along the concrete node evaluation into this
completedCorrection; completedCorrection_tendsto then identifies its native
limit. analyticPartial_tendsto supplies the analytic product limit. Equality
of the actual specialized finite products must still be derived from the
constructed original rho/x/y coordinates, retaining delta=(z^ell)/(rho^N).
No choice of delta=1, evaluation-map existence or original TempObj is assumed.
-/
noncomputable section
namespace Iut.SourceFaithful.GateAFiniteThetaCompletedProduct
open TateCurvesTheta GateANativeThetaCompletedIntegers GateACuspThetaLimit
open scoped Topology
open Filter

section Analytic
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def analyticPartial (T : TateParameter K) (v : Kˣ) (n : ℕ) : K :=
  ∏ j ∈ Finset.range n,
    (1 + (T.q : K)^j * ((T.q : K) * -(v : K))) *
      (1 + (T.q : K)^j * ((T.q : K) * ((T.q : K) * -(v : K)⁻¹)))

lemma analyticPartial_tendsto (T : TateParameter K) (v : Kˣ) :
    Tendsto (analyticPartial T v) atTop
      (𝓝 (GateAFiniteThetaSourceProduct.analyticCorrection T v)) := by
  exact ((T.multipliable_thetaProdFactor ((T.q : K) * -(v : K))).hasProd.mul
    (T.multipliable_thetaProdFactor ((T.q : K) * ((T.q : K) * -(v : K)⁻¹))).hasProd).tendsto_prod_nat

end Analytic

section Completed
variable (p : ℕ) [Fact p.Prime]

/-- The actual adic correction in the native completed valuation integers. -/
def completedCorrection (a x y : CompletedIntegers p)
    (hpos : 0 < ‖a‖) (hlt : ‖a‖ < 1) {M : ℕ} (hM : 0 < M) : CompletedIntegers p := by
  letI := principal_adicComplete p a hpos hlt
  exact thetaCorrection (Ideal.span {a}) x y a
    (Ideal.subset_span (Set.mem_singleton a)) hM

/-- Adic error bounds become genuine norm convergence, with no discrete-valuation premise. -/
lemma completedCorrection_tendsto (a x y : CompletedIntegers p)
    (hpos : 0 < ‖a‖) (hlt : ‖a‖ < 1) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun n => ((partialCorrection x y a M n : CompletedIntegers p) : ℂ_[p]))
      atTop (𝓝 ((completedCorrection p a x y hpos hlt hM : CompletedIntegers p) : ℂ_[p])) := by
  letI := principal_adicComplete p a hpos hlt
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hlt
  refine ⟨n, ?_⟩
  intro m hm
  have hmem := thetaCorrection_spec (Ideal.span {a}) x y a
    (Ideal.subset_span (Set.mem_singleton a)) hM m
  have hb : ‖partialCorrection x y a M m - completedCorrection p a x y hpos hlt hM‖ ≤ ‖a‖^m := by
    have hbmem : partialCorrection x y a M m - completedCorrection p a x y hpos hlt hM ∈
        Metric.closedBall (0 : CompletedIntegers p) (‖a‖^m) := by
      rw [← principal_pow_eq_ball]
      exact hmem
    simpa only [Metric.mem_closedBall, dist_zero_right] using hbmem
  calc
    dist ((partialCorrection x y a M m : CompletedIntegers p) : ℂ_[p])
        ((completedCorrection p a x y hpos hlt hM : CompletedIntegers p) : ℂ_[p]) =
      ‖partialCorrection x y a M m - completedCorrection p a x y hpos hlt hM‖ := by
      rw [dist_eq_norm]
      rfl
    _ ≤ ‖a‖^m := hb
    _ ≤ ‖a‖^n := pow_le_pow_of_le_one (norm_nonneg a) hlt.le hm
    _ < ε := hn

end Completed
end Iut.SourceFaithful.GateAFiniteThetaCompletedProduct
#print axioms Iut.SourceFaithful.GateAFiniteThetaCompletedProduct.analyticPartial_tendsto
#print axioms Iut.SourceFaithful.GateAFiniteThetaCompletedProduct.completedCorrection_tendsto
