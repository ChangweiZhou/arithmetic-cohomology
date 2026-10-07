import RequestProject.Parshin.PrymAdelicPacket.BoundaryClass
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCorrelatedPacket

/-!
Vertical self-pairing correction for the correlated determinant packet.

Farkas--Ludwig, *The Kodaira dimension of the moduli space of Prym
varieties*, Proposition 1.6 proves [E] = -2 c1(P), <E,E> = -2 r,
and <P,P> = -r/2; Proposition 1.7 at i = 1 gives q = lambda - r/4:
https://ems.press/content/serial-article-files/31723?nt=1
Their Section 1.1 treats the characteristic-zero partial compactification
of smooth and irreducible one-node curves. The tame one-node formula
below retains both root-label identification and ramification pullback
as geometric inputs and uses the existing actual 32-moved-label census.

The variable V denotes a self-pairing CLASS, not the vertical divisor
itself. These are conditional identities in additive class groups.
The bilinear maps below are supplied actual additive maps; they are not
a constructed geometric Deligne pairing. No root family, root sheaf,
determinant-of-cohomology producer, arithmetic degree, Quillen metric,
or one-sided bound is fabricated. In particular the algebraic class
identity does not identify metrized arithmetic lines or their degrees.
The separating specialization separately assumes ordinary root classes
q_eta = lambda and zero self-pairing classes. Neither a full-boundary
extension nor a dyadic assertion follows from the one-node source.
-/

variable {A : Type*} [AddCommGroup A]

/-- General finite packet class with the same sixth-power root factors.
Its geometric interpretation requires independently supplied line classes. -/
def finiteBoundaryPacketClass {I : Type*} [Fintype I] (target : A) (q : I → A) : A :=
  (Fintype.card I : ℤ) • target - (6 : ℤ) • ∑ eta, q eta

/-- Twelfth packet power plus the individual root self-pairing correction. -/
def verticalCorrectedBoundaryClass {I : Type*} [Fintype I]
    (target : A) (q V : I → A) : A :=
  (12 : ℤ) • finiteBoundaryPacketClass target q + (36 : ℤ) • ∑ eta, V eta

/-- The actual additive bi-homomorphism computes the self-pairing
coefficient from the exceptional divisor relation. Geometry identifying
the supplied map with the Deligne pairing is still external. -/
theorem exceptional_divisor_self_pairing_four {C : Type*} [AddCommGroup C]
    (pairing : C →+ C →+ A) (root exceptional : C) (r : A)
    (hroot : exceptional = (-2 : ℤ) • root)
    (hexception : pairing exceptional exceptional = (-2 : ℤ) • r) :
    (4 : ℤ) • pairing root root = (-2 : ℤ) • r := by
  rw [hroot] at hexception
  simpa only [map_zsmul, AddMonoidHom.zsmul_apply, smul_smul,
    neg_mul_neg, Int.reduceMul] using hexception

/-- The source's half-ramification relation follows from the divisor
inputs after explicit integer cancellation in a torsion-free class group. -/
theorem root_self_pairing_twice_of_exceptional [IsAddTorsionFree A]
    {C : Type*} [AddCommGroup C]
    (pairing : C →+ C →+ A) (root exceptional : C) (r : A)
    (hroot : exceptional = (-2 : ℤ) • root)
    (hexception : pairing exceptional exceptional = (-2 : ℤ) • r) :
    (2 : ℤ) • pairing root root = -r := by
  have hh := exceptional_divisor_self_pairing_four pairing root exceptional r hroot hexception
  apply zsmul_right_injective (by norm_num : (2 : ℤ) ≠ 0)
  change (2 : ℤ) • ((2 : ℤ) • pairing root root) = (2 : ℤ) • (-r)
  simpa [smul_smul] using hh

/-- Sum of the individual standard quarter-ramification corrections. -/
theorem four_finite_twisted_class_sum {I : Type*} [Fintype I]
    (lambda : A) (q r : I → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta) :
    (4 : ℤ) • (∑ eta, q eta) =
      (4 * (Fintype.card I : ℤ)) • lambda - ∑ eta, r eta := by
  classical
  calc
    (4 : ℤ) • (∑ eta, q eta) = ∑ eta, (4 : ℤ) • q eta := Finset.smul_sum
    _ = ∑ eta, ((4 : ℤ) • lambda - r eta) :=
      Finset.sum_congr rfl (fun eta _ => hq eta)
    _ = (4 * (Fintype.card I : ℤ)) • lambda - ∑ eta, r eta := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ← natCast_zsmul, smul_smul]
      rw [mul_comm (Fintype.card I : ℤ) 4]

/-- Aggregates per-root self-pairings without assuming the desired
total correction coefficient or a torsion-free class group. -/
theorem twice_vertical_class_sum {I : Type*} [Fintype I] (r V : I → A)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta) :
    (2 : ℤ) • (∑ eta, V eta) = -(∑ eta, r eta) := by
  classical
  rw [Finset.smul_sum]
  simp_rw [hV]
  simp

/-- General finite-size cancellation. The quarter source correction
and half self-pairing correction cancel before any integer division.
This is an identity of supplied algebraic classes, not arithmetic RR. -/
theorem vertical_corrected_boundary_class {I : Type*} [Fintype I]
    (target lambda delta : A) (q r V : I → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (htarget : target = (13 : ℤ) • lambda - delta) :
    verticalCorrectedBoundaryClass target q V =
      (84 * (Fintype.card I : ℤ)) • lambda -
        (12 * (Fintype.card I : ℤ)) • delta := by
  have hqsum := four_finite_twisted_class_sum lambda q r hq
  have hVsum := twice_vertical_class_sum r V hV
  calc
    verticalCorrectedBoundaryClass target q V =
        (12 * (Fintype.card I : ℤ)) • target -
        (18 : ℤ) • ((4 : ℤ) • ∑ eta, q eta) +
        (18 : ℤ) • ((2 : ℤ) • ∑ eta, V eta) := by
      unfold verticalCorrectedBoundaryClass finiteBoundaryPacketClass
      module
    _ = (12 * (Fintype.card I : ℤ)) • target -
        (18 : ℤ) • ((4 * (Fintype.card I : ℤ)) • lambda - ∑ eta, r eta) +
        (18 : ℤ) • (-(∑ eta, r eta)) := by rw [hqsum, hVsum]
    _ = (84 * (Fintype.card I : ℤ)) • lambda -
        (12 * (Fintype.card I : ℤ)) • delta := by rw [htarget]; module

/-- Supplying the algebraic Noether class relation rewrites the corrected
packet as 7n W - 5n delta. It does not supply an arithmetic Noether theorem. -/
theorem vertical_corrected_boundary_class_noether {I : Type*} [Fintype I]
    (target lambda delta W : A) (q r V : I → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (htarget : target = (13 : ℤ) • lambda - delta)
    (hW : W = (12 : ℤ) • lambda - delta) :
    verticalCorrectedBoundaryClass target q V =
      (7 * (Fintype.card I : ℤ)) • W - (5 * (Fintype.card I : ℤ)) • delta := by
  rw [vertical_corrected_boundary_class target lambda delta q r V hq hV htarget, hW]
  module

theorem finite_boundary_packet_class_fin63 (target : A) (q : Fin 63 → A) :
    finiteBoundaryPacketClass target q = PrymAdelicPacket.packetBoundaryClass target q := by
  simp [finiteBoundaryPacketClass, PrymAdelicPacket.packetBoundaryClass]

/-- The actual 63-factor coefficient, after general finite cancellation. -/
theorem vertical_corrected_boundary_class_fin63 (target lambda delta : A)
    (q r V : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (htarget : target = (13 : ℤ) • lambda - delta) :
    (12 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q +
      (36 : ℤ) • (∑ eta, V eta) =
        (5292 : ℤ) • lambda - (756 : ℤ) • delta := by
  have hh := vertical_corrected_boundary_class target lambda delta q r V hq hV htarget
  simpa [verticalCorrectedBoundaryClass, finite_boundary_packet_class_fin63] using hh

theorem vertical_corrected_boundary_class_fin63_noether (target lambda delta W : A)
    (q r V : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (htarget : target = (13 : ℤ) • lambda - delta)
    (hW : W = (12 : ℤ) • lambda - delta) :
    (12 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q +
      (36 : ℤ) • (∑ eta, V eta) = (441 : ℤ) • W - (315 : ℤ) • delta := by
  have hh := vertical_corrected_boundary_class_noether target lambda delta W q r V hq hV htarget hW
  simpa [verticalCorrectedBoundaryClass, finite_boundary_packet_class_fin63] using hh

open PrymMultiNode in
/-- Per-root self-pairings and the geometric simple-ramification
pullback, combined with the actual 32-label census, produce this total.
The total itself is not assumed. -/
theorem four_vertical_class_sum_one_node (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (delta0 : A) (r V : Fin 63 → A)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    (4 : ℤ) • (∑ eta, V eta) = (-32 : ℤ) • delta0 := by
  have hVsum := twice_vertical_class_sum r V hV
  have hr := PrymAdelicPacket.one_node_ramification_sum_twice v hv roots delta0 r hpullback
  calc
    (4 : ℤ) • (∑ eta, V eta) = (2 : ℤ) • ((2 : ℤ) • ∑ eta, V eta) := by abel
    _ = (2 : ℤ) • (-(∑ eta, r eta)) := by rw [hVsum]
    _ = (-32 : ℤ) • delta0 := by rw [smul_neg, hr]; abel

open PrymMultiNode in
theorem vertical_class_sum_one_node [IsAddTorsionFree A]
    (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (delta0 : A) (r V : Fin 63 → A)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    (∑ eta, V eta) = (-8 : ℤ) • delta0 := by
  apply zsmul_right_injective (by norm_num : (4 : ℤ) ≠ 0)
  change (4 : ℤ) • (∑ eta, V eta) = (4 : ℤ) • ((-8 : ℤ) • delta0)
  rw [four_vertical_class_sum_one_node v hv roots delta0 r V hV hpullback]
  abel

open PrymMultiNode in
/-- The required correction -288 delta0 is derived without integer
cancellation, so no torsion-free hypothesis is needed. -/
theorem vertical_correction_one_node (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (delta0 : A) (r V : Fin 63 → A)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    (36 : ℤ) • (∑ eta, V eta) = (-288 : ℤ) • delta0 := by
  calc
    (36 : ℤ) • (∑ eta, V eta) = (9 : ℤ) • ((4 : ℤ) • ∑ eta, V eta) := by abel
    _ = (-288 : ℤ) • delta0 := by
      rw [four_vertical_class_sum_one_node v hv roots delta0 r V hV hpullback]
      abel

open PrymMultiNode in
/-- Before the self-pairing correction, the tame nonseparating packet
has coefficient -468 at its twelfth power. -/
theorem twelfth_packet_boundary_class_one_node (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (target lambda delta0 : A) (q r : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    (12 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q =
      (5292 : ℤ) • lambda - (468 : ℤ) • delta0 := by
  have hr := PrymAdelicPacket.one_node_ramification_sum_twice v hv roots delta0 r hpullback
  have hh := PrymAdelicPacket.four_packet_boundary_class_one_node target lambda delta0 q r hq htarget hr
  calc
    (12 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q =
        (3 : ℤ) • ((4 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q) := by abel
    _ = (5292 : ℤ) • lambda - (468 : ℤ) • delta0 := by rw [hh]; abel

open PrymMultiNode in
/-- The actual label count gives the separate raw and vertical terms;
their sum agrees with the general corrected class identity. -/
theorem vertical_corrected_boundary_class_one_node (v : Vector 3) (hv : v ≠ 0)
    (roots : Fin 63 ≃ {x : Label 3 // x ∈ nonzeroLabels 3})
    (target lambda delta0 : A) (q r V : Fin 63 → A)
    (hq : ∀ eta, (4 : ℤ) • q eta = (4 : ℤ) • lambda - r eta)
    (hV : ∀ eta, (2 : ℤ) • V eta = -r eta)
    (htarget : target = (13 : ℤ) • lambda - delta0)
    (hpullback : ∀ eta, (2 : ℤ) • r eta =
      if transvection v (roots eta).val ≠ (roots eta).val then delta0 else 0) :
    verticalCorrectedBoundaryClass target q V =
      (5292 : ℤ) • lambda - (756 : ℤ) • delta0 := by
  unfold verticalCorrectedBoundaryClass
  rw [finite_boundary_packet_class_fin63,
    twelfth_packet_boundary_class_one_node v hv roots target lambda delta0 q r hq htarget hpullback,
    vertical_correction_one_node v hv roots delta0 r V hV hpullback]
  abel

/-- Ordinary separating source classes give the uncorrected packet
class directly. Identifying these inputs with actual roots is external. -/
theorem packet_boundary_class_separating (target lambda delta1 : A) (q : Fin 63 → A)
    (hq : ∀ eta, q eta = lambda)
    (htarget : target = (13 : ℤ) • lambda - delta1) :
    PrymAdelicPacket.packetBoundaryClass target q =
      (441 : ℤ) • lambda - (63 : ℤ) • delta1 := by
  unfold PrymAdelicPacket.packetBoundaryClass
  simp_rw [hq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← natCast_zsmul]
  rw [htarget]
  abel

theorem twelfth_packet_boundary_class_separating (target lambda delta1 : A)
    (q : Fin 63 → A) (hq : ∀ eta, q eta = lambda)
    (htarget : target = (13 : ℤ) • lambda - delta1) :
    (12 : ℤ) • PrymAdelicPacket.packetBoundaryClass target q =
      (5292 : ℤ) • lambda - (756 : ℤ) • delta1 := by
  rw [packet_boundary_class_separating target lambda delta1 q hq htarget]
  abel

/-- At an ordinary separating node the supplied self-pairing classes
vanish, and the corrected class equals its uncorrected twelfth power. -/
theorem vertical_corrected_boundary_class_separating (target lambda delta1 : A)
    (q V : Fin 63 → A) (hq : ∀ eta, q eta = lambda) (hV : ∀ eta, V eta = 0)
    (htarget : target = (13 : ℤ) • lambda - delta1) :
    verticalCorrectedBoundaryClass target q V =
      (5292 : ℤ) • lambda - (756 : ℤ) • delta1 := by
  unfold verticalCorrectedBoundaryClass
  rw [finite_boundary_packet_class_fin63]
  simp_rw [hV]
  simp only [Finset.sum_const_zero, smul_zero, add_zero]
  exact twelfth_packet_boundary_class_separating target lambda delta1 q hq htarget

end ArithCoh.Parshin.PrymCorrelatedPacket
