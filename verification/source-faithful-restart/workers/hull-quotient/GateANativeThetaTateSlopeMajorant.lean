import GateANativeThetaTateCoordinateDerivativeTerms
import GateANativeThetaTateDerivativeDenominators
import Mathlib.Analysis.Normed.Group.Tannery

/-! SOURCE ONLY. Actual p-adic slope majorant, derived from the literal
rational difference quotients and constructed denominator ball. No RCLike,
preconnectedness, non-torsion or whole-series derivative premise is used. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateSlopeMajorant
open Filter Topology TateCurvesTheta
open GateANativeThetaTateCoordinateDerivativeTerms GateANativeThetaTateDerivativeDenominators
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

def slopeTerm (u : Kˣ) (h : K) (n : ℤ) : K :=
  (xSummand T n ((u : K)+h)-xSummand T n (u : K))/h

private theorem real_bound (A U c d : ℝ) (hA : 0<A) (hU : 0<U) (hc : 0<c)
    (hd : c*max 1 (A*U)≤d) :
    A*(max 1 (A*U))^2/d^4≤A/c^4 ∧
    A*(max 1 (A*U))^2/d^4≤(A⁻¹*(U⁻¹)^2)/c^4 := by
  let M := max 1 (A*U)
  have hM : 0<M := zero_lt_one.trans_le (le_max_left _ _)
  have hM2 : 1≤M^2 := one_le_pow₀ (le_max_left _ _)
  have hred : A*M^2/d^4≤A/(c^4*M^2) := by
    calc
      _ ≤ A*M^2/(c*M)^4 := div_le_div_of_nonneg_left
        (mul_nonneg hA.le (sq_nonneg _)) (pow_pos (mul_pos hc hM) 4)
        (pow_le_pow_left₀ (mul_nonneg hc.le hM.le) hd 4)
      _ = _ := by field_simp [hc.ne',hM.ne'];ring
  constructor
  · exact hred.trans (div_le_div_of_nonneg_left hA.le (pow_pos hc 4)
      (le_mul_of_one_le_right (pow_nonneg hc.le 4) hM2))
  · have hsq : (A*U)^2≤M^2 :=
      pow_le_pow_left₀ (mul_nonneg hA.le hU.le) (le_max_right _ _) 2
    calc
      _ ≤ A/(c^4*M^2) := hred
      _ ≤ A/(c^4*(A*U)^2) := div_le_div_of_nonneg_left hA.le
        (mul_pos (pow_pos hc 4) (sq_pos_of_pos (mul_pos hA hU)))
        (mul_le_mul_of_nonneg_left hsq (pow_nonneg hc.le 4))
      _ = _ := by field_simp [hA.ne',hU.ne',hc.ne'];ring

/-- Exact slope rational expression for a genuine nearby point. -/
theorem slopeTerm_eq (u : Kˣ) (h : K) (hh : h≠0) (n : ℤ)
    (hu : 1-(T.q : K)^n*(u : K)≠0)
    (huh : 1-(T.q : K)^n*((u : K)+h)≠0) :
    slopeTerm T u h n = (T.q : K)^n*(1-((T.q : K)^n)^2*(u : K)*((u : K)+h))/
      ((1-(T.q : K)^n*((u : K)+h))^2*(1-(T.q : K)^n*(u : K))^2) := by
  unfold slopeTerm xSummand
  field_simp [hh,hu,huh]
  <;> ring

/-- Uniform real summable geometric bound on ALL exact Tate difference
quotients in one DERIVED neighborhood, including its value h=0. -/
theorem exists_uniformSlopeMajorant (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    ∃ ε B : ℝ,0<ε ∧ 0<B ∧ Summable (fun n : ℤ => B*‖(T.q : K)‖^n.natAbs) ∧
      ∀ h : K,‖h‖<ε → ∀ n : ℤ,‖slopeTerm T u h n‖≤B*‖(T.q : K)‖^n.natAbs := by
  obtain ⟨c,hc0,hc1,hc⟩ := exists_denominatorScale T u hu
  obtain ⟨ε,hε,hball⟩ := exists_uniform_denominatorBall T u hu
  let U := ‖(u : K)‖
  let B := max 1 (U⁻¹)^2/c^4
  have hU : 0<U := norm_pos_iff.mpr u.ne_zero
  have hB : 0<B := div_pos (zero_lt_one.trans_le (le_max_left _ _)) (pow_pos hc0 4)
  have hg : Summable (fun n : ℤ => ‖(T.q : K)‖^n.natAbs) := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      simpa using summable_geometric_of_lt_one (norm_nonneg (T.q : K)) T.norm_lt_one
  refine ⟨ε,B,hε,hB,hg.mul_left B,fun h hh n => ?_⟩
  let k := n.natAbs
  change ‖slopeTerm T u h n‖≤B*‖(T.q : K)‖^k
  by_cases hh0 : h=0
  · simp only [slopeTerm,hh0,add_zero,sub_self,zero_div,norm_zero]
    exact mul_nonneg hB.le (pow_nonneg (norm_nonneg _) _)
  obtain ⟨hunorm,hdennorm⟩ := hball h hh
  have hd0 : 0<‖1-(T.q : K)^n*(u : K)‖ :=
    norm_pos_iff.mpr (T.one_sub_qzpow_mul_ne_zero hu n)
  have hdn : 1-(T.q : K)^n*((u : K)+h)≠0 := by
    apply norm_pos_iff.mp
    rw [hdennorm n]
    exact hd0
  let A := ‖(T.q : K)^n‖
  let d := ‖1-(T.q : K)^n*(u : K)‖
  let M := max 1 (A*U)
  have hA : 0<A := norm_pos_iff.mpr (zpow_ne_zero n T.q.ne_zero)
  have hden : c*max 1 (A*U)≤d := by simpa only [norm_mul] using hc n
  have hnum : ‖1-((T.q : K)^n)^2*(u : K)*((u : K)+h)‖≤M^2 := by
    calc
      _ ≤ max 1 ‖((T.q : K)^n)^2*(u : K)*((u : K)+h)‖ := by
        simpa only [norm_one] using GateAKernels.ThetaTriple.norm_sub_le_max_ultra (1 : K)
          (((T.q : K)^n)^2*(u : K)*((u : K)+h))
      _ = max 1 (A^2*U*U) := by rw [norm_mul,norm_mul,norm_pow,hunorm]
      _ ≤ M^2 := max_le (one_le_pow₀ (le_max_left _ _)) (by
        have hsq : (A*U)^2≤M^2 :=
          pow_le_pow_left₀ (mul_nonneg hA.le hU.le) (le_max_right _ _) 2
        nlinarith)
  have hnorm : ‖slopeTerm T u h n‖≤A*M^2/d^4 := by
    rw [slopeTerm_eq T u h hh0 n (T.one_sub_qzpow_mul_ne_zero hu n) hdn,
      norm_div,norm_mul,norm_mul,norm_pow,norm_pow,hdennorm n]
    change A*‖1-((T.q : K)^n)^2*(u : K)*((u : K)+h)‖/(d^2*d^2)≤_
    rw [show d^2*d^2=d^4 by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hA.le) (pow_nonneg (norm_nonneg _) 4)
  have hr := real_bound A U c d hA hU hc0 hden
  have hcases : n=(k : ℤ) ∨ n=-(k : ℤ) := Int.natAbs_eq n
  rcases hcases with hn | hn
  · refine hnorm.trans (hr.1.trans ?_)
    change ‖(T.q : K)^n‖/c^4≤B*‖(T.q : K)‖^k
    rw [norm_zpow,hn,zpow_natCast]
    calc
      _ = (1/c^4)*‖(T.q : K)‖^k := by ring
      _ ≤ B*‖(T.q : K)‖^k := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hc0.le 4))
        (pow_nonneg (norm_nonneg _) _)
  · refine hnorm.trans (hr.2.trans ?_)
    change (‖(T.q : K)^n‖⁻¹*(U⁻¹)^2)/c^4≤B*‖(T.q : K)‖^k
    rw [norm_zpow,hn,zpow_neg,zpow_natCast,inv_inv]
    calc
      _ = ((U⁻¹)^2/c^4)*‖(T.q : K)‖^k := by ring
      _ ≤ B*‖(T.q : K)‖^k := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hc0.le 4))
        (pow_nonneg (norm_nonneg _) _)

end Iut.SourceFaithful.GateANativeThetaTateSlopeMajorant
#print axioms Iut.SourceFaithful.GateANativeThetaTateSlopeMajorant.slopeTerm
#print axioms Iut.SourceFaithful.GateANativeThetaTateSlopeMajorant.slopeTerm_eq
#print axioms Iut.SourceFaithful.GateANativeThetaTateSlopeMajorant.exists_uniformSlopeMajorant
