import ActualNativeTateBase

/-! SOURCE ONLY. The original retained nonzero r defines the SAME actual
integer-ring topology as the true maximal ideal. r need not be a uniformizer.
No full radical integer topology, norm-isometry or formal model is assumed. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology
open NumberField Iut.LocalConstruct Topology
open ActualNativeTateBase
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hb : Iut.IsBadK D w)

/-- Principal powers of the LITERAL retained r are exact original norm balls. -/
theorem principalPower_mem_iff (a : Integers D w) (n : ℕ) :
    a∈(Ideal.span {parameter D w htwo hb})^n ↔
      ‖(a : Iut.completionAt D.Kt w)‖≤‖Iut.qrootOf D w‖^n := by
  constructor
  · intro ha
    rw [Ideal.span_singleton_pow] at ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    change ‖(Iut.qrootOf D w)^n*(b : Iut.completionAt D.Kt w)‖≤_
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _)
      ((mem_integers_iff D w _).mp b.property)
  · intro ha
    have hr : Iut.qrootOf D w≠0 := Iut.qrootOf_ne_zero D w
    have hd : (a : Iut.completionAt D.Kt w)/(Iut.qrootOf D w)^n ∈ Integers D w := by
      apply (mem_integers_iff D w _).mpr
      rw [norm_div,norm_pow]
      exact (div_le_one (pow_pos (norm_pos_iff.mpr hr) n)).mpr ha
    rw [Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨⟨(a : Iut.completionAt D.Kt w)/(Iut.qrootOf D w)^n,hd⟩,?_⟩
    apply Subtype.ext
    exact mul_div_cancel₀ _ (pow_ne_zero n hr)

theorem principalPower_eq_ball (n : ℕ) :
    (((Ideal.span {parameter D w htwo hb})^n : Ideal (Integers D w)) : Set (Integers D w)) =
      Metric.closedBall 0 (‖Iut.qrootOf D w‖^n) := by
  ext a
  simpa only [Metric.mem_closedBall,dist_zero_right] using
    principalPower_mem_iff D w htwo hb a n

/-- Both ideal systems are cofinal, without falsely making r a uniformizer. -/
theorem exists_maximalPower_le_principal (n : ℕ) :
    ∃ m : ℕ,(maximalIdeal D w)^m≤(Ideal.span {parameter D w htwo hb})^n := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers D w)
  obtain ⟨hpos,hlt⟩ := uniformizer_norm D w hπ
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (pow_pos (norm_pos_iff.mpr (Iut.qrootOf_ne_zero D w)) n) hlt
  refine ⟨m,fun a ha => ?_⟩
  apply (principalPower_mem_iff D w htwo hb a n).mpr
  have hball := ha
  change a∈(((maximalIdeal D w)^m : Ideal (Integers D w)) : Set (Integers D w)) at hball
  rw [maximalIdeal_pow_eq_ball D w hπ m] at hball
  have hn : ‖(a : Iut.completionAt D.Kt w)‖≤‖(π : Iut.completionAt D.Kt w)‖^m := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hball
  exact hn.trans hm.le

theorem principalPower_le_maximal (n : ℕ) :
    (Ideal.span {parameter D w htwo hb})^n≤(maximalIdeal D w)^n := by
  apply pow_le_pow_left'
  apply Ideal.span_le.mpr
  intro a ha
  rcases Set.mem_singleton_iff.mp ha with rfl
  exact parameter_mem D w htwo hb

/-- The original norm topology is principal(r)-adic as well as maximal-ideal-adic. -/
theorem original_parameter_isAdic : IsAdic (Ideal.span {parameter D w htwo hb}) := by
  rw [isAdic_iff]
  constructor
  · intro n
    rw [principalPower_eq_ball]
    exact IsUltrametricDist.isOpen_closedBall 0
      (pow_pos (norm_pos_iff.mpr (Iut.qrootOf_ne_zero D w)) n).ne'
  · intro s hs
    obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (qroot_norm_lt_one D w htwo hb)
    refine ⟨n,?_⟩
    rw [principalPower_eq_ball]
    exact Set.Subset.trans (Metric.closedBall_subset_ball hn) hεs

/-- Completeness concerns ONLY the checked actual finite DVR, never O_Jdouble. -/
theorem original_parameter_adicComplete :
    IsAdicComplete (Ideal.span {parameter D w htwo hb}) (Integers D w) where
  toIsPrecomplete := (original_parameter_isAdic D w htwo hb).isPrecomplete_iff.mpr inferInstance
  toIsHausdorff := (original_parameter_isAdic D w htwo hb).isHausdorff_iff.mpr inferInstance

end Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.principalPower_mem_iff
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.principalPower_eq_ball
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.exists_maximalPower_le_principal
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.principalPower_le_maximal
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.original_parameter_isAdic
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalParameterTopology.original_parameter_adicComplete
