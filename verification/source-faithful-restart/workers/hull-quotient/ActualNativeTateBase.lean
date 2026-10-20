import ActualInitialThetaGaussianPilot
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# The genuine complete adic integer base of the original Tate curve

The source Tate-chain construction needs q in an ideal of definition.
The actual normalized root need not lie in pO in a ramified field.
We retain the TRUE completion integers and maximal ideal instead.
No finite scalar substitute is used for this base.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualNativeTateBase
open NumberField Iut.LocalConstruct Topology
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (w : FinitePlace D.Kt)

/-- The actual integer ring for the genuine discrete valuation of the selected completion. -/
abbrev Integers := w.maximalIdeal.adicCompletionIntegers D.Kt

instance integersDVR : IsDiscreteValuationRing (Integers D w) := inferInstance
instance integersNoetherian : IsNoetherianRing (Integers D w) := inferInstance

/-- The original completion's actual maximal ideal, rather than an unjustified pO ideal. -/
abbrev maximalIdeal : Ideal (Integers D w) := IsLocalRing.maximalIdeal _

theorem maximalIdeal_fg : (maximalIdeal D w).FG := (maximalIdeal D w).fg_of_isNoetherianRing

/-- Norm bounds and the original discrete valuation define exactly the same integer ring. -/
theorem mem_integers_iff (x : Iut.completionAt D.Kt w) :
    x ∈ (Integers D w : Set (Iut.completionAt D.Kt w)) ↔ ‖x‖ ≤ 1 := by
  exact (Valued.toNormedField.norm_le_one_iff (Γ₀ := WithZero (Multiplicative ℤ)) (x := x)).symm

/-- The actual completed local integer ring is closed, hence complete. -/
instance integersComplete : CompleteSpace (Integers D w) :=
  (Valued.isClosed_integer (Iut.completionAt D.Kt w)).completeSpace_coe

/-- Powers of the actual maximal ideal are the exact closed valuation balls. -/
theorem maximalIdeal_pow_eq_ball {π : Integers D w} (hπ : Irreducible π) (n : ℕ) :
    (((maximalIdeal D w)^n : Ideal (Integers D w)) : Set (Integers D w)) =
      Metric.closedBall 0 (‖(π : Iut.completionAt D.Kt w)‖ ^ n) := by
  ext x
  have heq : (((maximalIdeal D w)^n : Ideal (Integers D w)) : Set (Integers D w)) =
      {y : Integers D w | (Valued.v : Valuation (Iut.completionAt D.Kt w)
        (WithZero (Multiplicative ℤ))) y ≤ Valued.v (π : Iut.completionAt D.Kt w)^n} :=
    (Valuation.valuationSubring.integers
      (Valued.v : Valuation (Iut.completionAt D.Kt w) (WithZero (Multiplicative ℤ)))).maximalIdeal_pow_eq_setOf_le_v_algebraMap_pow hπ n
  rw [heq]
  simp only [Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
  have h := (Valued.toNormedField.norm_le_iff (Γ₀ := WithZero (Multiplicative ℤ))
    (x := (x : Iut.completionAt D.Kt w)) (x' := ((π : Iut.completionAt D.Kt w)^n)))
  simpa only [map_pow,norm_pow,AddSubgroupClass.coe_norm] using h.symm

/-- The genuine uniformizer has strictly contracting nonzero norm. -/
theorem uniformizer_norm {π : Integers D w} (hπ : Irreducible π) :
    0 < ‖(π : Iut.completionAt D.Kt w)‖ ∧ ‖(π : Iut.completionAt D.Kt w)‖ < 1 := by
  have hne : (π : Iut.completionAt D.Kt w) ≠ 0 := by
    exact_mod_cast hπ.ne_zero
  refine ⟨norm_pos_iff.mpr hne,?_⟩
  apply (Valued.toNormedField.norm_lt_one_iff (Γ₀ := WithZero (Multiplicative ℤ))).mpr
  apply (Valuation.mem_maximalIdeal_iff (K := Iut.completionAt D.Kt w) (v := (Valued.v : Valuation (Iut.completionAt D.Kt w) (WithZero (Multiplicative ℤ))))).mp
  exact hπ.not_isUnit

/-- The topology already carried by the TRUE completion integers is maximal-ideal-adic. -/
theorem integers_isAdic : IsAdic (maximalIdeal D w) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers D w)
  obtain ⟨hpos,hlt⟩ := uniformizer_norm D w hπ
  rw [isAdic_iff]
  constructor
  · intro n
    rw [maximalIdeal_pow_eq_ball D w hπ n]
    exact IsUltrametricDist.isOpen_closedBall 0 (pow_pos hpos n).ne'
  · intro s hs
    obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hlt
    refine ⟨n,?_⟩
    rw [maximalIdeal_pow_eq_ball D w hπ n]
    exact Set.Subset.trans (Metric.closedBall_subset_ball hn) hεs

/-- Adic completeness is proved from the actual complete valued-field topology. -/
instance integersAdicComplete : IsAdicComplete (maximalIdeal D w) (Integers D w) where
  toIsPrecomplete := (integers_isAdic D w).isPrecomplete_iff.mpr inferInstance
  toIsHausdorff := (integers_isAdic D w).isHausdorff_iff.mpr inferInstance

variable (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
include hw in
/-- The genuine original normalized Tate root contracts in its prescribed local field. -/
theorem qroot_norm_lt_one : ‖Iut.qrootOf D htwo w‖ < 1 := by
  have hn : 2 * D.ℓ ≠ 0 := Nat.mul_ne_zero (by decide) D.prime.ℓ_prime.ne_zero
  apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) hn).mp
  rw [← norm_pow,Iut.qrootOf_spec D htwo hw]
  exact (D.tate.S w hw).t.norm_lt_one

/-- The ORIGINAL source root as an element of the true completion integers. -/
def parameter : Integers D w :=
  ⟨Iut.qrootOf D htwo w,(mem_integers_iff D w _).mpr (qroot_norm_lt_one D w htwo hw).le⟩

/-- The true source root belongs to the proved ideal of definition. -/
theorem parameter_mem : parameter D w htwo hw ∈ maximalIdeal D w := by
  apply (Valuation.mem_maximalIdeal_iff (K := Iut.completionAt D.Kt w) (v := (Valued.v : Valuation (Iut.completionAt D.Kt w) (WithZero (Multiplicative ℤ))))).mpr
  exact (Valued.toNormedField.norm_lt_one_iff (Γ₀ := WithZero (Multiplicative ℤ))).mp (qroot_norm_lt_one D w htwo hw)

end Iut.SourceFaithful.ActualNativeTateBase


-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualNativeTateBase.Integers
#print axioms Iut.SourceFaithful.ActualNativeTateBase.integersDVR
#print axioms Iut.SourceFaithful.ActualNativeTateBase.integersNoetherian
#print axioms Iut.SourceFaithful.ActualNativeTateBase.maximalIdeal
#print axioms Iut.SourceFaithful.ActualNativeTateBase.maximalIdeal_fg
#print axioms Iut.SourceFaithful.ActualNativeTateBase.mem_integers_iff
#print axioms Iut.SourceFaithful.ActualNativeTateBase.integersComplete
#print axioms Iut.SourceFaithful.ActualNativeTateBase.maximalIdeal_pow_eq_ball
#print axioms Iut.SourceFaithful.ActualNativeTateBase.uniformizer_norm
#print axioms Iut.SourceFaithful.ActualNativeTateBase.integers_isAdic
#print axioms Iut.SourceFaithful.ActualNativeTateBase.integersAdicComplete
#print axioms Iut.SourceFaithful.ActualNativeTateBase.qroot_norm_lt_one
#print axioms Iut.SourceFaithful.ActualNativeTateBase.parameter
#print axioms Iut.SourceFaithful.ActualNativeTateBase.parameter_mem
