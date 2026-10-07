import RequestProject.Parshin.PrymMultiNode.Census
import Mathlib.Algebra.Group.Torsion
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymAdelicPacket

/-!
Conditional additive class calculations for the direct 63-root packet.

Farkas--Ludwig, *The Kodaira dimension of the moduli space of Prym
varieties*, Proposition 1.7 at i = 1, proves q_eta = lambda - r_eta/4
on the partial compactification containing smooth and irreducible
one-node curves. Section 1.1 and Example 1.4 specify the scope and the
simple ramification over that boundary:
https://ems.press/content/serial-article-files/31723?nt=1

Here the geometric class identities are explicit inputs. The results
do not construct a root cover, universal Prym sheaf, determinant of
cohomology, arithmetic degree, metric, or upper bound. In particular,
they assert neither a higher-codimension extension nor a dyadic formula.
The target class relation 13 lambda - delta is also supplied externally.
The one-node specialization uses an actual finite transvection count,
but retains the geometric divisor pullback as a separate hypothesis.
No cancellation of a nonzero integer is used without torsion-freeness.
-/

variable {A : Type*} [AddCommGroup A]

/-- The additive class expression of lambda_2^63 times all root
determinant lines to exponent -6. Identifying it with a constructed
Picard class requires the determinant-line and class producers. -/
def packetBoundaryClass (target : A) (q : Fin 63 → A) : A :=
  (63 : ℤ) • target - (6 : ℤ) • ∑ eta, q eta

/-- The target minus four ordinary Hodge classes. Its interpretation as
a Petri determinant line is external to this additive calculation. -/
def petriBoundaryClass (target lambda : A) : A :=
  target - (4 : ℤ) • lambda

/-- Clearing the source-backed quarter correction avoids any assumption
that the additive class group has no torsion. -/
theorem four_twisted_class_sum (lambda : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta) :
    (4 : ℤ) • (∑ eta, q eta) = (252 : ℤ) • lambda - ∑ eta, r eta := by
  classical
  calc
    (4 : ℤ) • (∑ eta, q eta) = ∑ eta, (4 : ℤ) • q eta := Finset.smul_sum
    _ = ∑ eta, ((4 : ℤ) • lambda - r eta) :=
      Finset.sum_congr rfl (fun eta _ => hq eta)
    _ = (252 : ℤ) • lambda - ∑ eta, r eta := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← natCast_zsmul, smul_smul]
      norm_num

/-- Exact boundary correction for the packet. Both class identities are
inputs, rather than results about an unspecified geometric family. -/
theorem four_packet_boundary_class (target lambda delta : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta) :
    (4 : ℤ) • packetBoundaryClass target q =
      (1764 : ℤ) • lambda - (252 : ℤ) • delta + (6 : ℤ) • ∑ eta, r eta := by
  have hs := four_twisted_class_sum lambda q r hq
  calc
    (4 : ℤ) • packetBoundaryClass target q =
        (252 : ℤ) • target - (6 : ℤ) • ((4 : ℤ) • ∑ eta, q eta) := by
      unfold packetBoundaryClass
      abel
    _ = (252 : ℤ) • target - (6 : ℤ) •
        ((252 : ℤ) • lambda - ∑ eta, r eta) := by rw [hs]
    _ = (1764 : ℤ) • lambda - (252 : ℤ) • delta +
        (6 : ℤ) • ∑ eta, r eta := by rw [htarget]; abel

/-- The interior identity H63 = 49 Petri acquires this exact boundary
correction; no degree inequality follows from this identity alone. -/
theorem four_packet_minus_petri_boundary_class
    (target lambda delta : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta) :
    (4 : ℤ) • (packetBoundaryClass target q -
        (49 : ℤ) • petriBoundaryClass target lambda) =
      -(56 : ℤ) • delta + (6 : ℤ) • ∑ eta, r eta := by
  rw [smul_sub, four_packet_boundary_class target lambda delta q r hq htarget]
  unfold petriBoundaryClass
  rw [htarget]
  abel

open PrymMultiNode in
/-- The moved nonzero labels of an actual genus-three transvection. -/
def oneNodeMovedLabels (v : Vector 3) : Finset (Label 3) :=
  (nonzeroLabels 3).filter (fun x => transvection v x ≠ x)

open PrymMultiNode in
/-- Reuses the established 63-label and 31-fixed-label census, rather
than assuming a desired number of ramified roots. -/
theorem one_node_moved_label_count (v : Vector 3) (hv : v ≠ 0) :
    (oneNodeMovedLabels v).card = 32 := by
  classical
  have hf : ((nonzeroLabels 3).filter (fun x => transvection v x = x)).card = 31 := by
    simpa [fixedCount, ghostAction, transvection] using single_cycle_fixed_count v hv
  have hc := Finset.card_filter_add_card_filter_not
    (s := nonzeroLabels 3) (fun x => transvection v x = x)
  rw [hf, label_count] at hc
  change 31 + (oneNodeMovedLabels v).card = 63 at hc
  omega

open PrymMultiNode in
/-- On a common tame label cover, each moved label's ramification
divisor pulls back to the reduced local node divisor, while delta0
pulls back to twice that divisor. Those geometric identifications are
the explicit `hpullback` input. This proves the sum from actual labels. -/
theorem one_node_ramification_sum_twice (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (delta0 : A) (r : Fin 63 → A)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    (2 : ℤ) • (∑ eta, r eta) = (32 : ℤ) • delta0 := by
  classical
  rw [Finset.smul_sum]
  simp_rw [hpullback]
  have hsum : (∑ eta : Fin 63,
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) =
      ∑ x ∈ nonzeroLabels 3, if transvection v x ≠ x then delta0 else 0 := by
    apply Finset.sum_bij (fun eta _ => (roots eta).val)
    · intro eta _
      exact (roots eta).property
    · intro eta _ eta' _ h
      exact roots.injective (Subtype.ext h)
    · intro x hx
      refine ⟨roots.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (roots.apply_symm_apply ⟨x, hx⟩)
    · intro eta _
      rfl
  rw [hsum, ← Finset.sum_filter]
  change ∑ _x ∈ oneNodeMovedLabels v, delta0 = _
  rw [Finset.sum_const, one_node_moved_label_count v hv]
  exact (natCast_zsmul delta0 32).symm

/-- Conditional one-node specialization with the doubled ramification
sum retained. It is valid even in an additive group with torsion. -/
theorem four_packet_boundary_class_one_node (target lambda delta0 : A)
    (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hr : (2 : ℤ) • (∑ eta, r eta) = (32 : ℤ) • delta0) :
    (4 : ℤ) • packetBoundaryClass target q =
      (1764 : ℤ) • lambda - (156 : ℤ) • delta0 := by
  have hs : (6 : ℤ) • (∑ eta, r eta) = (96 : ℤ) • delta0 := by
    calc
      (6 : ℤ) • (∑ eta, r eta) = (3 : ℤ) • ((2 : ℤ) • ∑ eta, r eta) := by abel
      _ = (96 : ℤ) • delta0 := by rw [hr]; abel
  rw [four_packet_boundary_class target lambda delta0 q r hq htarget, hs]
  abel

theorem four_packet_minus_petri_class_one_node (target lambda delta0 : A)
    (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hr : (2 : ℤ) • (∑ eta, r eta) = (32 : ℤ) • delta0) :
    (4 : ℤ) • (packetBoundaryClass target q -
        (49 : ℤ) • petriBoundaryClass target lambda) = (40 : ℤ) • delta0 := by
  rw [smul_sub, four_packet_boundary_class_one_node target lambda delta0 q r hq htarget hr]
  unfold petriBoundaryClass
  rw [htarget]
  abel

/-- Integer cancellation is stated separately. Rational Picard-class
models satisfy this extra torsion-free condition; arbitrary Picard
groups need not. -/
theorem packet_boundary_class_one_node [IsAddTorsionFree A]
    (target lambda delta0 : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hr : (2 : ℤ) • (∑ eta, r eta) = (32 : ℤ) • delta0) :
    packetBoundaryClass target q = (441 : ℤ) • lambda - (39 : ℤ) • delta0 := by
  apply zsmul_right_injective (by norm_num : (4 : ℤ) ≠ 0)
  change (4 : ℤ) • packetBoundaryClass target q =
    (4 : ℤ) • ((441 : ℤ) • lambda - (39 : ℤ) • delta0)
  rw [four_packet_boundary_class_one_node target lambda delta0 q r hq htarget hr]
  abel

theorem packet_minus_petri_class_one_node [IsAddTorsionFree A]
    (target lambda delta0 : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hr : (2 : ℤ) • (∑ eta, r eta) = (32 : ℤ) • delta0) :
    packetBoundaryClass target q - (49 : ℤ) • petriBoundaryClass target lambda =
      (10 : ℤ) • delta0 := by
  apply zsmul_right_injective (by norm_num : (4 : ℤ) ≠ 0)
  change (4 : ℤ) • (packetBoundaryClass target q -
    (49 : ℤ) • petriBoundaryClass target lambda) = (4 : ℤ) • ((10 : ℤ) • delta0)
  rw [four_packet_minus_petri_class_one_node target lambda delta0 q r hq htarget hr]
  abel

end ArithCoh.Parshin.PrymAdelicPacket
