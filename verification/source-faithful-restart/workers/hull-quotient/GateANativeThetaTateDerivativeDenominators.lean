import TateCurvesTheta.TateCurve.Parametrization

/-! SOURCE ONLY. Construct an actual neighborhood on which EVERY rational Tate
summand denominator keeps its norm. At most one q^n*u has norm1. That term's
actual nonzero denominator is retained, including small residue-characteristic2
values; no uniform radius/non-torsion/norm2=1 premise is inserted. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateDerivativeDenominators
open TateCurvesTheta
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (T : TateParameter K)

/-- A derived positive scale controls all actual denominators, with the ONE
possible norm1 index handled by its literal original denominator. -/
theorem exists_denominatorScale (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    ∃ c : ℝ,0<c ∧ c≤1 ∧ ∀ n : ℤ,
      c*max 1 ‖(T.q : K)^n*(u : K)‖≤‖1-(T.q : K)^n*(u : K)‖ := by
  classical
  by_cases hc : ∃ n : ℤ,‖(T.q : K)^n*(u : K)‖=1
  · obtain ⟨n0,hn0⟩ := hc
    have hd : 0<‖1-(T.q : K)^n0*(u : K)‖ :=
      norm_pos_iff.mpr (T.one_sub_qzpow_mul_ne_zero hu n0)
    refine ⟨min 1 ‖1-(T.q : K)^n0*(u : K)‖,lt_min zero_lt_one hd,le_min_left _ _,fun n => ?_⟩
    by_cases hn : ‖(T.q : K)^n*(u : K)‖=1
    · have he : n=n0 := by
        apply zpow_right_injective₀ (norm_pos_iff.mpr T.q.ne_zero) T.norm_lt_one.ne
        rw [norm_mul,norm_zpow] at hn hn0
        exact mul_right_cancel₀ (norm_pos_iff.mpr u.ne_zero).ne' (hn.trans hn0.symm)
      subst n
      rw [hn0,max_self,mul_one]
      exact le_min_right _ _
    · rw [T.norm_one_sub_of_norm_ne_one hn]
      exact mul_le_of_le_one_left (zero_le_one.trans (le_max_left _ _)) (le_min_left _ _)
  · refine ⟨1,zero_lt_one,le_rfl,fun n => ?_⟩
    have hn : ‖(T.q : K)^n*(u : K)‖≠1 := fun h => hc ⟨n,h⟩
    rw [T.norm_one_sub_of_norm_ne_one hn,one_mul]

/-- A concrete norm-ball around u controls ALL n simultaneously, so nearby
points remain nonzero and off every actual identity-orbit pole. -/
theorem exists_uniform_denominatorBall (u : Kˣ)
    (hu : ∀ n : ℤ,(T.q : K)^n*(u : K)≠1) :
    ∃ ε : ℝ,0<ε ∧ ∀ h : K,‖h‖<ε →
      ‖(u : K)+h‖=‖(u : K)‖ ∧ ∀ n : ℤ,
      ‖1-(T.q : K)^n*((u : K)+h)‖=‖1-(T.q : K)^n*(u : K)‖ := by
  obtain ⟨c,hc0,hc1,hc⟩ := exists_denominatorScale T u hu
  refine ⟨c*‖(u : K)‖,mul_pos hc0 (norm_pos_iff.mpr u.ne_zero),fun h hh => ?_⟩
  have hhu : ‖h‖<‖(u : K)‖ :=
    hh.trans_le (mul_le_of_le_one_left (norm_nonneg _) hc1)
  constructor
  · rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hhu.ne',max_eq_left hhu.le]
  · intro n
    have ha : 0<‖(T.q : K)^n‖ := norm_pos_iff.mpr (zpow_ne_zero n T.q.ne_zero)
    have hsmall : ‖(T.q : K)^n*h‖<‖1-(T.q : K)^n*(u : K)‖ := by
      calc
        _ = ‖(T.q : K)^n‖*‖h‖ := norm_mul _ _
        _ < ‖(T.q : K)^n‖*(c*‖(u : K)‖) := mul_lt_mul_of_pos_left hh ha
        _ = c*‖(T.q : K)^n*(u : K)‖ := by rw [norm_mul];ring
        _ ≤ c*max 1 ‖(T.q : K)^n*(u : K)‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) hc0.le
        _ ≤ _ := hc n
    rw [show 1-(T.q : K)^n*((u : K)+h) =
      (1-(T.q : K)^n*(u : K))+(-((T.q : K)^n*h)) by ring]
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by
      rw [norm_neg]
      exact hsmall.ne'),norm_neg,max_eq_left hsmall.le]

end Iut.SourceFaithful.GateANativeThetaTateDerivativeDenominators
#print axioms Iut.SourceFaithful.GateANativeThetaTateDerivativeDenominators.exists_denominatorScale
#print axioms Iut.SourceFaithful.GateANativeThetaTateDerivativeDenominators.exists_uniform_denominatorBall
