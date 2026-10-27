import GateANativeThetaLaurentFormalSection
import Iut.SourceFaithful.Algebra.ContractingIdealKernel

/-! SOURCE ONLY. Evaluate the CONSTRUCTED completion limit through a genuine
ideal-preserving coefficient/point map. No theta/model/evaluation value is an
input; the actual original evalHom is the intended specialization. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation
open Filter Topology
open GateANativeThetaLaurentFormalSection GateANativeThetaLaurentIntegralBounds
universe u v
variable (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
  (cplus cminus : ℕ→R)
  (hdecay : ∀ k : ℕ,∃ M : ℕ,∀ n≥M,cplus n∈I^k ∧ cminus n∈I^k)

/-- The actual completion limit of the specified partial POLYNOMIALS. -/
def completedSection : RestrictedPowerSeries R I 2 :=
  Classical.choose (exists_completedSection R I hI cplus cminus hdecay)

theorem completedSection_spec (k : ℕ) :
    completedPartial R I cplus cminus hdecay k-
      completedSection R I hI cplus cminus hdecay ∈
      (RestrictedPowerSeries.idealOfDefinition R I 2)^k :=
  Classical.choose_spec (exists_completedSection R I hI cplus cminus hdecay) k

variable {K : Type v} [NormedField K] [IsUltrametricDist K]
  (e : RestrictedPowerSeries R I 2 →+* UnitBall (K := K))
  (a : UnitBall (K := K)) (ha : ‖(a : K)‖<1)
  (he : (RestrictedPowerSeries.idealOfDefinition R I 2).map e≤Ideal.span {a})

/-- The image of the explicit partial polynomials tends to the image of the
actual completion limit, by a derived contracting ideal-power bound. -/
theorem evaluatedPartial_tendsto :
    Tendsto (fun k : ℕ => (e (completedPartial R I cplus cminus hdecay k) : K)) atTop
      (𝓝 (e (completedSection R I hI cplus cminus hdecay) : K)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε ha
  refine ⟨N,fun m hm => ?_⟩
  have hs := completedSection_spec R I hI cplus cminus hdecay m
  have hi := Ideal.mem_map_of_mem e hs
  rw [Ideal.map_pow] at hi
  have hb := (pow_le_pow_left' he m) hi
  have hn := (GateAKernels.Task4.mem_span_singleton_pow_iff a m
    (e (completedPartial R I cplus cminus hdecay m-
      completedSection R I hI cplus cminus hdecay))).mp hb
  have hbound : ‖(e (completedPartial R I cplus cminus hdecay m) : K)-
      (e (completedSection R I hI cplus cminus hdecay) : K)‖≤‖(a : K)‖^m := by
    simpa only [map_sub,Subring.coe_sub] using hn
  rw [dist_eq_norm]
  exact hbound.trans_lt ((pow_le_pow_of_le_one (norm_nonneg _) ha.le hm).trans_lt hN)

/-- Equality with ANY independently derived analytic limit follows from
uniqueness, rather than a chosen desired evaluation premise in the section. -/
theorem completedSection_eval_eq {s : K}
    (hs : Tendsto (fun k : ℕ => (e (completedPartial R I cplus cminus hdecay k) : K)) atTop (𝓝 s)) :
    (e (completedSection R I hI cplus cminus hdecay) : K)=s :=
  tendsto_nhds_unique (evaluatedPartial_tendsto R I hI cplus cminus hdecay e a ha he) hs

end Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation.completedSection
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation.completedSection_spec
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation.evaluatedPartial_tendsto
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentSectionEvaluation.completedSection_eval_eq
