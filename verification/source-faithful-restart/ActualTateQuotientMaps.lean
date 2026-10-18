import TateCurvesTheta.TateCurve.Quotient
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
The two degree-two maps on the ACTUAL Tate analytic quotients. For s²=q,
the covering map sends [u] modulo s^Z to [u²] modulo q^Z; its dual sends
[u] modulo q^Z to [u] modulo s^Z. These are the actual multiplicative
uniformization groups, with their quotient topologies, not replacement
groups for a geometric covering. The point-group realization on the
Weierstrass Tate curves is supplied by ActualTateCurveMaps.

Source binding: EtTh section 1, the covering with U=Ü²; the existing
Andre/TateObjectDouble.lean identifies the corresponding Tate isogeny
as E_s -> E_q and the dual-kernel point as [s] on E_q.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.ActualTateQuotientMaps

open TateCurvesTheta

universe u
variable {K : Type u} [NormedField K] (S Q : TateParameter K) (hsq : S.q ^ 2 = Q.q)

lemma root_power (hsq : S.q ^ 2 = Q.q) (n : ℤ) : S.q ^ (2 * n) = Q.q ^ n := by
  rw [zpow_mul]
  norm_cast
  exact congrArg (fun a : Kˣ => a ^ n) hsq

lemma source_powers_map (hsq : S.q ^ 2 = Q.q) :
    S.qpowers ≤ (Q.qpowers).comap (powMonoidHom 2) := by
  change Subgroup.zpowers S.q ≤ _
  rw [Subgroup.zpowers_le, Subgroup.mem_comap]
  change S.q ^ 2 ∈ Q.qpowers
  rw [hsq]
  exact Q.toTateDatum.q_mem_qpowers

lemma target_powers_le (hsq : S.q ^ 2 = Q.q) : Q.qpowers ≤ S.qpowers := by
  change Subgroup.zpowers Q.q ≤ Subgroup.zpowers S.q
  rw [Subgroup.zpowers_le, ← hsq]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers S.q) 2

def covering (hsq : S.q ^ 2 = Q.q) : S.AnalyticQuotient →* Q.AnalyticQuotient :=
  QuotientGroup.map S.qpowers Q.qpowers (powMonoidHom 2) (source_powers_map S Q hsq)

def dual (hsq : S.q ^ 2 = Q.q) : Q.AnalyticQuotient →* S.AnalyticQuotient :=
  QuotientGroup.map Q.qpowers S.qpowers (MonoidHom.id Kˣ) (target_powers_le S Q hsq)

@[simp] lemma covering_mk (a : Kˣ) :
    covering S Q hsq (S.toAnalyticQuotient a) = Q.toAnalyticQuotient (a ^ 2) := rfl

@[simp] lemma dual_mk (a : Kˣ) :
    dual S Q hsq (Q.toAnalyticQuotient a) = S.toAnalyticQuotient a := rfl

lemma dual_covering (a : S.AnalyticQuotient) :
    dual S Q hsq (covering S Q hsq a) = a ^ 2 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  change dual S Q hsq (covering S Q hsq (S.toAnalyticQuotient a)) =
    S.toAnalyticQuotient a ^ 2
  rw [covering_mk, dual_mk, map_pow]

lemma covering_dual (a : Q.AnalyticQuotient) :
    covering S Q hsq (dual S Q hsq a) = a ^ 2 := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  change covering S Q hsq (dual S Q hsq (Q.toAnalyticQuotient a)) =
    Q.toAnalyticQuotient a ^ 2
  rw [dual_mk, covering_mk, map_pow]

lemma covering_continuous : Continuous (covering S Q hsq) := by
  apply (QuotientGroup.isQuotientMap_mk S.qpowers).continuous_iff.mpr
  change Continuous (fun a : Kˣ => Q.toAnalyticQuotient (a ^ 2))
  exact QuotientGroup.continuous_mk.comp (continuous_id.pow 2)

lemma dual_continuous : Continuous (dual S Q hsq) := by
  apply (QuotientGroup.isQuotientMap_mk Q.qpowers).continuous_iff.mpr
  exact QuotientGroup.continuous_mk

lemma dual_surjective : Function.Surjective (dual S Q hsq) := by
  intro a
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  exact ⟨Q.toAnalyticQuotient a, rfl⟩

lemma root_notMem_target (hsq : S.q ^ 2 = Q.q) : S.q ∉ Q.qpowers := by
  intro h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  change Q.q ^ n = S.q at hn
  have heq : S.q ^ (2 * n) = S.q ^ (1 : ℤ) := by
    rw [root_power S Q hsq, hn, zpow_one]
  have hi := S.toTateDatum.q_zpow_injective heq
  omega

def dualKernelPoint : Q.AnalyticQuotient := Q.toAnalyticQuotient S.q

lemma dualKernelPoint_ne_one (hsq : S.q ^ 2 = Q.q) : dualKernelPoint S Q ≠ 1 := by
  intro h
  exact root_notMem_target S Q hsq ((QuotientGroup.eq_one_iff S.q).mp h)

lemma dualKernelPoint_sq (hsq : S.q ^ 2 = Q.q) : dualKernelPoint S Q ^ 2 = 1 := by
  rw [dualKernelPoint, ← map_pow, hsq, Q.toAnalyticQuotient_q]

/-- The dual has exactly the two kernel points 1 and the actual class of sqrt(q). -/
lemma dual_eq_one_iff (a : Q.AnalyticQuotient) :
    dual S Q hsq a = 1 ↔ a = 1 ∨ a = dualKernelPoint S Q := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  change dual S Q hsq (Q.toAnalyticQuotient a) = 1 ↔
    Q.toAnalyticQuotient a = 1 ∨ Q.toAnalyticQuotient a = dualKernelPoint S Q
  rw [dual_mk]
  constructor
  · intro h
    have hm : a ∈ S.qpowers := (QuotientGroup.eq_one_iff a).mp h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hm
    change S.q ^ n = a at hn
    subst a
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · left
      rw [root_power S Q hsq, map_zpow, Q.toAnalyticQuotient_q, one_zpow]
    · right
      rw [zpow_add, root_power S Q hsq, zpow_one, map_mul,
        map_zpow, Q.toAnalyticQuotient_q, one_zpow]
      change (1 : Q.AnalyticQuotient) * Q.toAnalyticQuotient S.q = Q.toAnalyticQuotient S.q
      exact one_mul (Q.toAnalyticQuotient S.q)
  · rintro (h | h)
    · have ha := (QuotientGroup.eq_one_iff a).mp h
      exact (QuotientGroup.eq_one_iff a).mpr (target_powers_le S Q hsq ha)
    · have hh : dual S Q hsq (Q.toAnalyticQuotient a) = 1 := by
        rw [h]
        change S.toAnalyticQuotient S.q = 1
        exact S.toAnalyticQuotient_q
      exact hh

lemma covering_surjective [IsAlgClosed K] : Function.Surjective (covering S Q hsq) := by
  intro a
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (n := 2) (by decide)
  have hb0 : b ≠ 0 := by
    intro h
    apply a.ne_zero
    rw [← hb, h, zero_pow two_ne_zero]
  let b' : Kˣ := Units.mk0 b hb0
  refine ⟨S.toAnalyticQuotient b', ?_⟩
  rw [covering_mk]
  apply congrArg Q.toAnalyticQuotient
  apply Units.ext
  exact hb

end Iut.SourceFaithful.ActualTateQuotientMaps
