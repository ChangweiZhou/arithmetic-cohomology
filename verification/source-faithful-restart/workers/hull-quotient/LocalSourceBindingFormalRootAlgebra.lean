import LocalSourceBindingNativeGerm
import Mathlib.RingTheory.AdjoinRoot

/-!
# Local root algebra and the original marked formal branch

This algebraic bridge applies to the actual FORMAL/local/completed rings
of an EtTh root-cover chart once those source rings and their map are
given. It does not require the analytic theta trivialization to descend
to a finite-level TempObj.Lv.L.B. In particular it does not manufacture
the missing canonical global RN/LN geometry or its monodromy.

For a local presentation B = A[T]/(T^ell-s1), the map B to the ORIGINAL
PadicAlgCl[[X]] is constructed from the actual base germ and the proved
nativeRootGerm. The signed normalized root maps exactly to that marked
root germ, with the retained completion embedding and original Gaussian
value. No root-of-unit witness, eta, hEval or arbitrary H-to-germ map is
an input. Source identification of A/B and coherent all-N actions remains
separate and explicit.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra

open PowerSeries

section Algebra
variable {A B : Type*} [CommRing A] [CommRing B]

/-- A local root-ring presentation, applicable to formal-chart rings;
no global monogenic or finite-level descent statement is included. -/
structure RootPresentation (N : ℕ) (s1 : Aˣ) (i : A →+* B) where
  equiv : AdjoinRoot (Polynomial.X^N - Polynomial.C (s1 : A)) ≃+* B
  equiv_base : ∀ a : A, equiv (AdjoinRoot.of _ a) = i a

namespace RootPresentation

variable {N : ℕ} {s1 : Aˣ} {i : A →+* B} (P : RootPresentation N s1 i)

def root : B := P.equiv (AdjoinRoot.root _)

theorem root_pow : P.root^N = i (s1 : A) := by
  have hr : (AdjoinRoot.root (Polynomial.X^N - Polynomial.C (s1 : A)))^N =
      AdjoinRoot.of _ (s1 : A) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X^N - Polynomial.C (s1 : A))
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] using h
  rw [root, ← map_pow, hr, P.equiv_base]

theorem root_isUnit (hN : N ≠ 0) : IsUnit P.root := by
  apply (isUnit_pow_iff hN).mp
  rw [P.root_pow]
  exact s1.isUnit.map i

def rootUnit (hN : N ≠ 0) : Bˣ := (P.root_isUnit hN).unit

theorem rootUnit_val (hN : N ≠ 0) : (P.rootUnit hN : B) = P.root :=
  (P.root_isUnit hN).unit_spec

theorem rootUnit_pow (hN : N ≠ 0) : P.rootUnit hN ^ N = Units.map i.toMonoidHom s1 := by
  apply Units.ext
  change (P.rootUnit hN : B)^N = i (s1 : A)
  rw [P.rootUnit_val, P.root_pow]

/-- tau is a LINE trivialization coefficient, distinct from the
tautological s1-root. -/
def normalizedRoot (hN : N ≠ 0) (tau : Aˣ) : Bˣ :=
  P.rootUnit hN / Units.map i.toMonoidHom tau

theorem normalizedRoot_pow (hN : N ≠ 0) (tau : Aˣ) :
    P.normalizedRoot hN tau ^ N = Units.map i.toMonoidHom (s1 / tau^N) := by
  rw [normalizedRoot, div_pow, P.rootUnit_pow, ← map_pow, ← map_div]

def lift {S : Type*} [CommRing S] (b : A →+* S) (r : S) (hr : r^N = b (s1 : A)) :
    B →+* S :=
  (AdjoinRoot.lift b r (by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hr, sub_self])).comp P.equiv.symm.toRingHom

theorem lift_base {S : Type*} [CommRing S] (b : A →+* S) (r : S)
    (hr : r^N = b (s1 : A)) (a : A) : P.lift b r hr (i a) = b a := by
  rw [← P.equiv_base]
  have heval : (Polynomial.X^N - Polynomial.C (s1 : A)).eval₂ b r = 0 := by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hr, sub_self]
  change AdjoinRoot.lift b r heval (P.equiv.symm (P.equiv (AdjoinRoot.of _ a))) = b a
  rw [P.equiv.symm_apply_apply, AdjoinRoot.lift_of]

theorem lift_root {S : Type*} [CommRing S] (b : A →+* S) (r : S)
    (hr : r^N = b (s1 : A)) : P.lift b r hr P.root = r := by
  have heval : (Polynomial.X^N - Polynomial.C (s1 : A)).eval₂ b r = 0 := by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hr, sub_self]
  change AdjoinRoot.lift b r heval (P.equiv.symm (P.equiv (AdjoinRoot.root _))) = r
  rw [P.equiv.symm_apply_apply, AdjoinRoot.lift_root]

theorem lift_unique {S : Type*} [CommRing S] (b : A →+* S) (r : S)
    (hr : r^N = b (s1 : A)) (e : B →+* S)
    (he : ∀ a : A, e (i a) = b a) (her : e P.root = r) : e = P.lift b r hr := by
  have h : e.comp P.equiv.toRingHom = (P.lift b r hr).comp P.equiv.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      change e (P.equiv (AdjoinRoot.of _ a)) = P.lift b r hr (P.equiv (AdjoinRoot.of _ a))
      rw [P.equiv_base, P.lift_base]
      exact he a
    · change e P.root = P.lift b r hr P.root
      rw [her, P.lift_root]
  ext a
  have hh := congrArg (fun e : AdjoinRoot _ →+* S => e (P.equiv.symm a)) h
  change e (P.equiv (P.equiv.symm a)) = P.lift b r hr (P.equiv (P.equiv.symm a)) at hh
  rw [P.equiv.apply_symm_apply] at hh
  exact hh

end RootPresentation
end Algebra

section Native
set_option backward.isDefEq.respectTransparency false
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualLocalFieldRealization
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingOddGerm LocalSourceBindingGermRoot
open RootPresentation

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

abbrev GeometricSeries := (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))⟦X⟧

local instance nativePadicAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (K h27 D w) := Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

def nativeGermEmbedding : (K h27 D w)⟦X⟧ →+* GeometricSeries h27 D w :=
  PowerSeries.map (completionEmbedding (ActualNonarchPrimeStrip.prime D w)
    (D.V.sectFin w)).toRingHom

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
variable {A B : Type*} [CommRing A] [CommRing B]
  {s1 : Aˣ} {i : A →+* B} (P : RootPresentation D.ℓ s1 i)
  (t : Aˣ) (b : A →+* GeometricSeries h27 D w)

/-- This is a base-FUNCTION germ equation, not a source class or an
assumed Kummer evaluation. It must come from the actual formal source. -/
def IsThetaBaseGerm : Prop :=
  Units.map b.toMonoidHom (s1 / t^D.ℓ) =
    Units.map (nativeGermEmbedding h27 D w).toMonoidHom
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)

variable (hbase : IsThetaBaseGerm (s1 := s1) h27 D w htwo hw hb z tau htau j t b)

def tautologicalGerm : (GeometricSeries h27 D w)ˣ :=
  Units.map b.toMonoidHom t *
    (Units.map (nativeGermEmbedding h27 D w).toMonoidHom
      (nativeRootGerm h27 D htwo w hw hb z tau htau j))⁻¹

include hbase in
theorem tautologicalGerm_pow :
    tautologicalGerm h27 D w htwo hw hb z tau htau j t b ^ D.ℓ =
      Units.map b.toMonoidHom s1 := by
  have he : Units.map b.toMonoidHom s1 / (Units.map b.toMonoidHom t)^D.ℓ =
      Units.map (nativeGermEmbedding h27 D w).toMonoidHom
        (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j) := by
    simpa only [IsThetaBaseGerm, map_div, map_pow] using hbase
  have hroot : (Units.map (nativeGermEmbedding h27 D w).toMonoidHom
      (nativeRootGerm h27 D htwo w hw hb z tau htau j))^D.ℓ =
      Units.map (nativeGermEmbedding h27 D w).toMonoidHom
        (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)⁻¹ :=
    (map_pow (Units.map (nativeGermEmbedding h27 D w).toMonoidHom) _ D.ℓ).symm.trans
      (congrArg (Units.map (nativeGermEmbedding h27 D w).toMonoidHom)
        (nativeRootGerm_pow h27 D htwo w hw hb z tau htau j))
  rw [tautologicalGerm, mul_pow, inv_pow, hroot, map_inv, inv_inv, ← he]
  rw [← mul_div_assoc, mul_div_cancel_left]

/-- Constructed map on the source LOCAL root ring. Its intended input
rings are actual formal/model charts, not a fictitious finite descent. -/
def markedBranch : B →+* GeometricSeries h27 D w :=
  P.lift b (tautologicalGerm h27 D w htwo hw hb z tau htau j t b)
    (congrArg (fun u : (GeometricSeries h27 D w)ˣ => (u : GeometricSeries h27 D w))
      (tautologicalGerm_pow h27 D w htwo hw hb z tau htau j t b hbase))

theorem markedBranch_base (a : A) :
    markedBranch h27 D w htwo hw hb z tau htau j P t b hbase (i a) = b a :=
  P.lift_base _ _ _ a

theorem markedBranch_root :
    markedBranch h27 D w htwo hw hb z tau htau j P t b hbase P.root =
      tautologicalGerm h27 D w htwo hw hb z tau htau j t b := P.lift_root _ _ _

theorem markedBranch_signedRoot :
    Units.map (markedBranch h27 D w htwo hw hb z tau htau j P t b hbase).toMonoidHom
      (P.normalizedRoot D.prime.ℓ_prime.ne_zero t)⁻¹ =
      Units.map (nativeGermEmbedding h27 D w).toMonoidHom
        (nativeRootGerm h27 D htwo w hw hb z tau htau j) := by
  have hr : Units.map
      (markedBranch h27 D w htwo hw hb z tau htau j P t b hbase).toMonoidHom
      (P.rootUnit D.prime.ℓ_prime.ne_zero) =
      tautologicalGerm h27 D w htwo hw hb z tau htau j t b := by
    apply Units.ext
    change markedBranch h27 D w htwo hw hb z tau htau j P t b hbase
      (P.rootUnit D.prime.ℓ_prime.ne_zero : B) = _
    rw [P.rootUnit_val, markedBranch_root]
  have ht : Units.map
      (markedBranch h27 D w htwo hw hb z tau htau j P t b hbase).toMonoidHom
      (Units.map i.toMonoidHom t) = Units.map b.toMonoidHom t := by
    apply Units.ext
    exact markedBranch_base h27 D w htwo hw hb z tau htau j P t b hbase t
  rw [normalizedRoot, map_inv, map_div, hr, ht, tautologicalGerm]
  rw [mul_div_cancel_left, inv_inv]

/-- The original constants square is retained for Galois/point use.
Only original K constants are fixed; source radical constants may map
by their actual embedding into the same algebraic closure. -/
theorem markedBranch_constants (aK : K h27 D w →+* A) (bK : K h27 D w →+* B)
    (hi : ∀ a, i (aK a) = bK a)
    (hbK : ∀ a, b (aK a) = PowerSeries.C
      (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) a))
    (a : K h27 D w) :
    markedBranch h27 D w htwo hw hb z tau htau j P t b hbase (bK a) =
      PowerSeries.C (completionEmbedding (ActualNonarchPrimeStrip.prime D w)
        (D.V.sectFin w) a) := by
  rw [← hi, markedBranch_base]
  exact hbK a

end Native
end Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra

#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.RootPresentation.root_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.RootPresentation.root_isUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.RootPresentation.normalizedRoot_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.RootPresentation.lift
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.RootPresentation.lift_unique
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.tautologicalGerm_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.markedBranch
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.markedBranch_signedRoot
#print axioms Iut.SourceFaithful.LocalSourceBindingFormalRootAlgebra.markedBranch_constants
