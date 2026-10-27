import GateANativeThetaTateSlopeMajorant

/-! SOURCE ONLY. Whole pinned X derivative by dominated convergence of EXACT
rational difference quotients over a p-adic field. No RCLike/mean-value,
non-torsion, derivative or psi2 premise. The displayed field function is the
literal pinned sum, agreeing with X at every unit. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative
open Filter Topology TateCurvesTheta
open GateANativeThetaTateCoordinateDerivativeTerms GateANativeThetaTateDerivativeDenominators
open GateANativeThetaTateSlopeMajorant
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

def xCoordinateField (x : K) : K := (∑' n : ℤ,xSummand T n x)-2*T.eisenstein 1

theorem xCoordinateField_unit (u : Kˣ) : xCoordinateField T (u : K)=T.X u := rfl

private theorem eventually_small (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ h : K in 𝓝[≠] (0 : K),‖h‖<ε := by
  have hb : Metric.ball (0 : K) ε∈𝓝[≠] (0 : K) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : K) hε)
  filter_upwards [hb] with h hh
  simpa only [Metric.mem_ball,dist_zero_right] using hh

private theorem sum_slope_eq (u : Kˣ) (h : K) (huh : (u : K)+h≠0) :
    (∑' n : ℤ,slopeTerm T u h n)=
      (xCoordinateField T ((u : K)+h)-xCoordinateField T (u : K))/h := by
  have hsnew : Summable (fun n : ℤ => xSummand T n ((u : K)+h)) :=
    T.Xterm_summable (Units.mk0 ((u : K)+h) huh)
  have hsold : Summable (fun n : ℤ => xSummand T n (u : K)) := T.Xterm_summable u
  unfold slopeTerm
  rw [tsum_div_const,hsnew.tsum_sub hsold]
  unfold xCoordinateField
  congr 1
  ring

/-- Actual whole-series derivative, with all domination/radius inputs derived
from the ORIGINAL off-orbit denominator condition. -/
theorem xCoordinateField_hasDerivAt_sum (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    HasDerivAt (xCoordinateField T) (∑' n : ℤ,derivativeTerm T u n) (u : K) := by
  obtain ⟨ε,B,hε,hB,hsum,hbound⟩ := exists_uniformSlopeMajorant T u hu
  have hlim : ∀ n : ℤ,Tendsto (fun h : K => slopeTerm T u h n) (𝓝[≠] (0 : K))
      (𝓝 (derivativeTerm T u n)) := by
    intro n
    have h := (xSummand_hasDerivAt T u hu n).tendsto_slope_zero
    simpa only [slopeTerm,smul_eq_mul,div_eq_mul_inv,mul_comm] using h
  have hb : ∀ᶠ h : K in 𝓝[≠] (0 : K),∀ n : ℤ,
      ‖slopeTerm T u h n‖≤B*‖(T.q : K)‖^n.natAbs := by
    filter_upwards [eventually_small ε hε] with h hh
    exact hbound h hh
  have hDCT := tendsto_tsum_of_dominated_convergence hsum hlim hb
  obtain ⟨δ,hδ,hball⟩ := exists_uniform_denominatorBall T u hu
  have he : ∀ᶠ h : K in 𝓝[≠] (0 : K),
      (∑' n : ℤ,slopeTerm T u h n)=
        (xCoordinateField T ((u : K)+h)-xCoordinateField T (u : K))/h := by
    filter_upwards [eventually_small δ hδ] with h hh
    have hn : (u : K)+h≠0 := norm_pos_iff.mp (by
      rw [(hball h hh).1]
      exact norm_pos_iff.mpr u.ne_zero)
    exact sum_slope_eq T u h hn
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [smul_eq_mul,div_eq_mul_inv,mul_comm] using hDCT.congr' he

/-- Genuine exact X derivative in the ORIGINAL Tate convention a1=1. -/
theorem xCoordinateField_hasDerivAt (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    HasDerivAt (xCoordinateField T) ((2*T.Y u+T.X u)/(u : K)) (u : K) := by
  have hsum : (∑' n : ℤ,derivativeTerm T u n)=(2*T.Y u+T.X u)/(u : K) := by
    apply (eq_div_iff u.ne_zero).mpr
    simpa only [mul_comm] using derivativeTerm_sum T u hu
  rw [← hsum]
  exact xCoordinateField_hasDerivAt_sum T u hu

/-- Literal algebraic psi2 derivative value; psi2 may vanish, including at
original commonzero. This theorem does NOT yet assert the sigma ψ2 formula. -/
theorem xCoordinateField_hasDerivAt_psi2 (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    HasDerivAt (xCoordinateField T)
      ((T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u)/(u : K)) (u : K) := by
  have hsum : (∑' n : ℤ,derivativeTerm T u n)=
      (T.tateCurve.ψ 2).evalEval (T.X u) (T.Y u)/(u : K) := by
    apply (eq_div_iff u.ne_zero).mpr
    simpa only [mul_comm] using candidate_sum_literal_psi2 T u hu
  rw [← hsum]
  exact xCoordinateField_hasDerivAt_sum T u hu

end Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative.xCoordinateField
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative.xCoordinateField_unit
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative.xCoordinateField_hasDerivAt_sum
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative.xCoordinateField_hasDerivAt
#print axioms Iut.SourceFaithful.GateANativeThetaTateCoordinateDerivative.xCoordinateField_hasDerivAt_psi2
