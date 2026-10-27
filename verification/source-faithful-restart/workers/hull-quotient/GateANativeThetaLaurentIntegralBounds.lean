import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! SOURCE ONLY. Two-endpoint analytic convergence gives an actual common
integral scaling and ideal-power tail divisibility. No integral coefficient
bound/decay, formal section, model equivalence or evaluation is assumed.
The valuation integer ring is literal; no full radical constants completion. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds
open Filter Topology
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

abbrev UnitBall := (NormedField.valuation (K := K)).integer

private theorem unitBall_mem_iff (x : K) : x ∈ UnitBall (K := K) ↔ ‖x‖≤1 := by
  change ‖x‖₊≤1 ↔ (‖x‖₊ : ℝ)≤1
  exact NNReal.coe_le_coe.symm

/-- Both endpoint families are bounded by ONE derived positive constant. -/
theorem twoEndpoint_bound (b : ℤ→K) (Q : K)
    (h1 : Summable b) (hQ : Summable fun n : ℤ => b n * Q^n) :
    ∃ B : ℝ, 0<B ∧ ∀ n : ℤ, ‖b n‖≤B ∧ ‖b n*Q^n‖≤B := by
  obtain ⟨B1,hB1⟩ := h1.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  obtain ⟨B2,hB2⟩ := hQ.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  refine ⟨max 1 (max B1 B2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n => ?_⟩
  constructor
  · exact (hB1 (Set.mem_range_self n)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB2 (Set.mem_range_self n)).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- ONE power of the original contracting parameter makes both families integral. -/
theorem exists_common_scale (b : ℤ→K) (Q r : K) (hr : ‖r‖<1)
    (h1 : Summable b) (hQ : Summable fun n : ℤ => b n*Q^n) :
    ∃ m : ℕ, ∀ n : ℤ, ‖r^m*b n‖≤1 ∧ ‖r^m*(b n*Q^n)‖≤1 := by
  obtain ⟨B,hB,hb⟩ := twoEndpoint_bound b Q h1 hQ
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hB) hr
  have hmB : ‖r‖^m*B≤1 := (le_div_iff₀ hB).mp hm.le
  refine ⟨m,fun n => ?_⟩
  constructor
  · rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (hb n).1 (pow_nonneg (norm_nonneg _) _)).trans hmB
  · rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_left (hb n).2 (pow_nonneg (norm_nonneg _) _)).trans hmB

/-- Actual division by the original r^k gives ideal membership, not an assumed
coefficient-integrality estimate. Works for nondiscrete valuation integers too. -/
theorem norm_bound_idealPower (r : UnitBall (K := K)) (hr : (r : K)≠0)
    (I : Ideal (UnitBall (K := K))) (hrI : r∈I) (c : K) (k : ℕ)
    (hc : ‖c‖≤‖(r : K)‖^k) :
    ∃ a : UnitBall (K := K), (a : K)=c ∧ a∈I^k := by
  have hr1 : ‖(r : K)‖≤1 := (unitBall_mem_iff _).mp r.property
  have hc1 : ‖c‖≤1 := hc.trans (pow_le_one₀ (norm_nonneg _) hr1)
  let a : UnitBall (K := K) := ⟨c,(unitBall_mem_iff c).mpr hc1⟩
  have hd : c/(r : K)^k ∈ UnitBall (K := K) := by
    apply (unitBall_mem_iff _).mpr
    rw [norm_div,norm_pow]
    exact (div_le_one (pow_pos (norm_pos_iff.mpr hr) k)).mpr hc
  have ha : a∈(Ideal.span {r})^k := by
    rw [Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨c/(r : K)^k,hd⟩,?_⟩
    apply Subtype.ext
    exact mul_div_cancel₀ c (pow_ne_zero k hr)
  refine ⟨a,rfl,?_⟩
  have hs : Ideal.span {r}≤I := Ideal.span_le.mpr (by
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hrI)
  exact (pow_le_pow_left' hs k) ha

/-- Norm convergence to zero derives eventual membership in EVERY actual I^k. -/
theorem tail_idealPower (r : UnitBall (K := K)) (hr : (r : K)≠0)
    (I : Ideal (UnitBall (K := K))) (hrI : r∈I) (f : ℕ→K)
    (hf : Tendsto f atTop (𝓝 0)) (k : ℕ) :
    ∃ M : ℕ, ∀ n≥M, ∃ a : UnitBall (K := K), (a : K)=f n ∧ a∈I^k := by
  have hε : 0<‖(r : K)‖^k := pow_pos (norm_pos_iff.mpr hr) k
  have he : ∀ᶠ n in atTop, ‖f n‖<‖(r : K)‖^k := by
    have h := (Metric.tendsto_nhds.mp hf) _ hε
    simpa only [dist_zero_right] using h
  obtain ⟨M,hM⟩ := eventually_atTop.1 he
  exact ⟨M,fun n hn => norm_bound_idealPower r hr I hrI (f n) k (hM n hn).le⟩

end Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds.twoEndpoint_bound
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds.exists_common_scale
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds.norm_bound_idealPower
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentIntegralBounds.tail_idealPower
