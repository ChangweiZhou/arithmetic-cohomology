import SourceThetaDataCarrier
import ActualOriginalThetaQEvaluationAnalytic
import Iut.Cor312.ThetaData.BadPlaceNorm
import Mathlib.Topology.Algebra.InfiniteSum.Field

/-!
# The original theta normalization is an INTEGRAL unit normalization

EtTh1.4(iii),1.9; IUTII1.4. The canonical raw eta orbit is only an
O_K-unit orbit. Thus merely dividing by an arbitrary NONZERO scalar would
not suffice. At the actual original odd bad place we prove the actual
normalizing signed-theta value has norm ONE, directly from its genuine
Jacobi product and the original bad-place hypotheses.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaQEvaluationIntegral
open NumberField WeierstrassCurve Iut.Anabelian TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualOriginalThetaQEvaluationPoints
open ActualOriginalThetaQEvaluationAnalytic
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))

/-- Actual elementary product on the SAME original Tate curve, for a topologically small c. -/
theorem small_product_norm_one (c : K h27 D w) (hc : ‖c‖ < 1) :
    ‖(localTate h27 D w hw).t.thetaProdFactor c‖ = 1 := by
  let T := (localTate h27 D w hw).t
  rw [TateParameter.thetaProdFactor,(T.multipliable_thetaProdFactor c).norm_tprod]
  have hf : ∀ n : ℕ, ‖1 + (T.q : K h27 D w)^n*c‖ = 1 := by
    intro n
    have hn : ‖(T.q : K h27 D w)^n*c‖ < 1 := by
      rw [norm_mul,norm_pow]
      exact (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (norm_nonneg _) T.norm_lt_one.le) (norm_nonneg c)).trans_lt
          (by simpa using hc)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by simpa only [norm_one] using hn.ne'),norm_one,max_eq_left hn.le]
  simp only [hf,tprod_one]

include hb in
/-- The original bad-place hypotheses give norm(2)=1, not a numerical normalization choice. -/
theorem norm_two : ‖(2 : K h27 D w)‖ = 1 := by
  exact (Iut.tameResidueChar_of_isBadPlace D.E D.prime.torsionField
    (fun v hv => by
      intro he
      have ho := D.global.bad_odd v hv
      rw [he] at ho
      norm_num at ho) hb).1

include hb in
/-- The actual unshifted unsigned theta value is an integral unit at the original bad place. -/
theorem theta_one_norm : ‖(localTate h27 D w hw).t.theta 1‖ = 1 := by
  let T := (localTate h27 D w hw).t
  rw [T.theta_eq_thetaProd 1,TateParameter.thetaProd,Units.val_one,mul_one,inv_one]
  rw [norm_mul,norm_mul,small_product_norm_one h27 D w hw _ (by
    simpa only [norm_neg] using T.norm_lt_one),
    small_product_norm_one h27 D w hw _ (by simpa only [mul_one] using T.norm_lt_one),
    one_mul]
  rw [T.thetaProdFactor_eq 1,norm_mul,show (1 : K h27 D w)+1 = 2 by norm_num,
    norm_two h27 D w hb,small_product_norm_one h27 D w hw _ (by
      simpa only [mul_one] using T.norm_lt_one),one_mul]
  norm_num

/-- Every actual fourth-root lift has norm1 in the original completion. -/
theorem fourth_root_norm (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) :
    ‖(tau : K h27 D w)‖ = 1 := by
  have h : ‖(tau : K h27 D w)‖^2 = 1 := by
    rw [← norm_pow]
    have ht : (tau : K h27 D w)^2 = -1 :=
      congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) htau
    rw [ht,norm_neg,norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h

include hb in
/-- The source standard-type normalization uses an ACTUAL O_K unit. -/
theorem raw_normalizer_norm_one (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) :
    ‖rawTheta h27 D w hw tau‖ = 1 := by
  rw [rawTheta,TateParameter.thetaOdd,show -(tau ^ 2) = (1 : (K h27 D w)ˣ) by
    rw [htau,neg_neg],norm_mul,fourth_root_norm h27 D w tau htau,
    theta_one_norm h27 D w hw hb,one_mul]

include hb in
/-- Both the actual normalizing scalar and its inverse lie in the native ring of integers. -/
theorem normalizer_integral (tau : (K h27 D w)ˣ) (htau : tau ^ 2 = -1) :
    ‖rawTheta h27 D w hw tau‖ ≤ 1 ∧ ‖(rawTheta h27 D w hw tau)⁻¹‖ ≤ 1 := by
  rw [norm_inv,raw_normalizer_norm_one h27 D w hw hb tau htau,inv_one]
  exact ⟨le_rfl,le_rfl⟩

end Iut.SourceFaithful.ActualOriginalThetaQEvaluationIntegral
