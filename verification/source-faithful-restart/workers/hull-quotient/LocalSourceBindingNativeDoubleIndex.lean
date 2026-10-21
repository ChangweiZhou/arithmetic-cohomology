import LocalSourceBindingNativeDoubleCover
import Mathlib.GroupTheory.Index

/-!
# The exact two-coset extension of the original native graph line

The original half-period is not in M: M is killed by the original odd
ell, whereas this nonzero point is killed by two. Every element of the
SAME doubledM has precisely one of the forms a or a+T with a in M.
Consequently M has relative index two in doubledM, and doubledM has
cardinality 2ell. These are actual original subgroup calculations, not
an inference from the integer `doubledCover.n = 2`.

This does not by itself identify the full EtTh formal doubled chain,
its LN/RN torsors or the degree of the finite-etale normalization map.
-/

noncomputable section
namespace Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingNativeDoubleCover
attribute [local instance low] Classical.propDecidable

section Groups
variable {G : Type*} [AddCommGroup G]

private theorem two_torsion_zsmul (T : G) (hT : 2 • T = 0) (n : ℤ) :
    n • T = 0 ∨ n • T = T := by
  have hTz : (2 : ℤ) • T = 0 := by
    rw [ofNat_zsmul]
    exact hT
  have hr : n • T = (n % 2) • T := by
    calc
      n • T = (n % 2 + 2 * (n / 2)) • T := by
        congr 1
        omega
      _ = (n % 2) • T := by
        rw [add_smul, mul_smul, smul_comm (2 : ℤ) (n / 2), hTz,
          smul_zero, add_zero]
  have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hm with hm | hm
  · left
    rw [hr, hm, zero_smul]
  · right
    rw [hr, hm, one_smul]

/-- The entire subgroup is the union of its two actual M-cosets. -/
theorem mem_sup_two_torsion_iff (M : AddSubgroup G) (T : G) (hT : 2 • T = 0)
    (P : G) :
    P ∈ M ⊔ AddSubgroup.zmultiples T ↔ ∃ a ∈ M, P = a ∨ P = a + T := by
  constructor
  · intro hP
    obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.mp hP
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    refine ⟨a, ha, ?_⟩
    rcases two_torsion_zsmul T hT n with hn0 | hnT
    · left
      rw [← hab, ← hn, hn0, add_zero]
    · right
      rw [← hab, ← hn, hnT]
  · rintro ⟨a, ha, rfl | rfl⟩
    · exact AddSubgroup.mem_sup_left ha
    · exact (M ⊔ AddSubgroup.zmultiples T).add_mem
        (AddSubgroup.mem_sup_left ha)
        (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T))

/-- Nontrivial order-two addition gives relative index exactly two. -/
theorem relIndex_sup_two_torsion (M : AddSubgroup G) (T : G)
    (hT : 2 • T = 0) (hnot : T ∉ M) :
    M.relIndex (M ⊔ AddSubgroup.zmultiples T) = 2 := by
  apply AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
  refine ⟨T, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples T), hnot, ?_⟩
  intro P hP
  obtain ⟨a, ha, hPa | hPa⟩ := (mem_sup_two_torsion_iff M T hT P).mp hP
  · right
    rw [hPa]
    exact ha
  · left
    rw [hPa, add_assoc, ← two_nsmul, hT, add_zero]
    exact ha
end Groups

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
  (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))

include hb in
/-- The actual half-period is outside the original mu_ell graph line. -/
theorem halfPeriodPoint_not_mem :
    halfPeriodPoint h27 D htwo w hw z ∉ (localCurve h27 D w).M := by
  intro hP
  have hEll : D.ℓ • halfPeriodPoint h27 D htwo w hw z = 0 := by
    apply AddSubgroup.torsionBy.nsmul_iff.mp
    apply (localTate h27 D w hw).graphLine_le_torsion D.ℓ
    rwa [← local_M h27 D w hw]
  obtain ⟨m, hm⟩ := ell_odd h27 D
  have hOdd : D.ℓ • halfPeriodPoint h27 D htwo w hw z =
      halfPeriodPoint h27 D htwo w hw z := by
    rw [hm, add_smul, one_smul, Nat.mul_comm 2 m, mul_smul,
      two_halfPeriodPoint h27 D htwo w hw hb z, smul_zero, zero_add]
  exact halfPeriodPoint_ne_zero h27 D htwo w hw hb z (hOdd.symm.trans hEll)

include hb in
/-- The SAME original M has exact relative index two in the constructed M'. -/
theorem originalM_relIndex_doubledM :
    (localCurve h27 D w).M.relIndex (doubledM h27 D htwo w hw z) = 2 :=
  relIndex_sup_two_torsion _ _ (two_halfPeriodPoint h27 D htwo w hw hb z)
    (halfPeriodPoint_not_mem h27 D htwo w hw hb z)

include hb in
/-- The original cardinal ell doubles without dropping its source subgroup. -/
theorem card_doubledM : Nat.card (doubledM h27 D htwo w hw z) = 2 * D.ℓ := by
  have hMul := AddSubgroup.relIndex_mul_relIndex
    (⊥ : AddSubgroup (OriginalPoint h27 D w)) (localCurve h27 D w).M
    (doubledM h27 D htwo w hw z) bot_le le_sup_left
  rw [AddSubgroup.relIndex_bot_left, AddSubgroup.relIndex_bot_left,
    originalM_relIndex_doubledM h27 D htwo w hw hb z] at hMul
  have hCard : Nat.card (localCurve h27 D w).M = D.ℓ :=
    (D.localData.bad_type w hw).2.2.2
  rw [hCard] at hMul
  exact hMul.symm.trans (Nat.mul_comm _ _)

end Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex.mem_sup_two_torsion_iff
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex.relIndex_sup_two_torsion
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex.halfPeriodPoint_not_mem
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex.originalM_relIndex_doubledM
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleIndex.card_doubledM
