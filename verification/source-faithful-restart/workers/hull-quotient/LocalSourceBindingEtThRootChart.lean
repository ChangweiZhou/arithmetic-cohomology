import LocalSourceBindingNativeGerm
import LocalSourceBindingNativeDoubleCover
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# An actual EtTh root-chart branch in the original completed local ring

UNVERIFIED / SUPERSEDED DRAFT. The finite-level algebraic chart premise
below is NOT automatically supplied by EtTh: its theta trivializations
live on the infinite formal chain and have no proved finite-level
descent. Use the CHECKED LocalSourceBindingFormalRootAlgebra for the
valid local universal-property algebra, then supply actual FORMAL chart
rings and original sheet/morphism geometry. This draft has no passing
artifact and supplies no canonical source witness or gate completion.

EtTh:789--813 constructs R_N from the graded line-bundle algebra, not
from a globally chosen function. A trivializing principal open does have
the presentation T^N-s1. Here the two rings are literal localizations of
the finite-level rings of ORIGINAL TempObj objects, and their map is the
localization of the ORIGINAL cover morphism.

Given that earlier geometric chart and its base germ, the lift to the
root chart is CONSTRUCTED by the universal property of AdjoinRoot. Its
marked reciprocal normalized root is the already constructed native
root germ, with the original z, tau and Gaussian label. No map from H
to a replacement germ group, source eta, hEval, or unit-Kummer premise
is used.

The chart and its analytic base-germ identification are explicit earlier
geometry inputs. This does not manufacture R_N or its coherent global
line-bundle actions from the local theta-model predicate, nor does it
identify an arbitrary actual root cover with the canonical EtTh cover.
-/
noncomputable section
set_option maxErrors 1

namespace Iut.SourceFaithful.LocalSourceBindingEtThRootChart

open CategoryTheory NumberField Iut.Anabelian PowerSeries Polynomial
open TemperedFundamentalGroups
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingOddGerm LocalSourceBindingGermRoot

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- The unchanged original tempered-cover category. -/
abbrev OriginalTempObj := TemperedFundamentalGroups.TempObj
  (canonicalValuationSubring (Iut.localCompletion (D.V.sectFin w)))
  (nativeAffine h27 D w).R (nativeAffine h27 D w).A

variable {h27 D w}

/-- The actual principal open on a finite-level source ring. -/
abbrev BaseOpen (Y : OriginalTempObj h27 D w) (f : Y.Lv.L.B) := Localization.Away f

/-- The inverse image of that SAME principal open under the original cover. -/
abbrev RootOpen {Y R : OriginalTempObj h27 D w} (pi : R ⟶ Y) (f : Y.Lv.L.B) :=
  Localization.Away (pi.φ.f f)

/-- This map is constructed from the original morphism, not supplied independently. -/
def originalOpenMap {Y R : OriginalTempObj h27 D w} (pi : R ⟶ Y) (f : Y.Lv.L.B) :
    BaseOpen Y f →+* RootOpen pi f :=
  IsLocalization.Away.map _ _ pi.φ.f.toRingHom f

theorem originalOpenMap_algebraMap {Y R : OriginalTempObj h27 D w}
    (pi : R ⟶ Y) (f : Y.Lv.L.B) (a : Y.Lv.L.B) :
    originalOpenMap pi f (algebraMap Y.Lv.L.B (BaseOpen Y f) a) =
      algebraMap R.Lv.L.B (RootOpen pi f) (pi.φ.f a) := by
  unfold originalOpenMap IsLocalization.Away.map
  rw [IsLocalization.map_eq]

/-- Fix the polynomial's coefficient ring before it is used in the
large native source presentation. -/
def rootPolynomial {A : Type*} [CommRing A] (N : ℕ) (s : A) : Polynomial A :=
  Polynomial.X^N - Polynomial.C s

/-- A LOCAL presentation of the named earlier graded root torsor. In
particular this does not assert global triviality of L_N. -/
structure OriginalRootChart (N : ℕ) where
  Y : OriginalTempObj h27 D w
  R : OriginalTempObj h27 D w
  pi : R ⟶ Y
  f : Y.Lv.L.B
  s1 : (BaseOpen (h27 := h27) (D := D) (w := w) Y f)ˣ
  presentation : AdjoinRoot (rootPolynomial
    (A := BaseOpen (h27 := h27) (D := D) (w := w) Y f) N
    (s1 : BaseOpen (h27 := h27) (D := D) (w := w) Y f)) ≃+*
    RootOpen (h27 := h27) (D := D) (w := w) (Y := Y) (R := R) pi f
  presentation_base : ∀ a : BaseOpen (h27 := h27) (D := D) (w := w) Y f,
    presentation (AdjoinRoot.of _ a) =
      originalOpenMap (h27 := h27) (D := D) (w := w) (Y := Y) (R := R) pi f a

namespace OriginalRootChart

variable {N : ℕ} (C : OriginalRootChart (h27 := h27) (D := D) (w := w) N)

abbrev BaseRing := BaseOpen (h27 := h27) (D := D) (w := w) C.Y C.f
abbrev RootRing := RootOpen (h27 := h27) (D := D) (w := w) (Y := C.Y) (R := C.R) C.pi C.f

/-- The original base-completion constants in the ACTUAL localized base. -/
def baseConstants : K h27 D w →+* C.BaseRing :=
  (algebraMap C.Y.Lv.L.B C.BaseRing).comp
    ((algebraMap (nativeAffine h27 D w).R C.Y.Lv.L.B).comp
      (algebraMap (Iut.localCompletion (D.V.sectFin w)) (nativeAffine h27 D w).R))

/-- The same original constants in the ACTUAL localized root cover. -/
def rootConstants : K h27 D w →+* C.RootRing :=
  (algebraMap C.R.Lv.L.B C.RootRing).comp
    ((algebraMap (nativeAffine h27 D w).R C.R.Lv.L.B).comp
      (algebraMap (Iut.localCompletion (D.V.sectFin w)) (nativeAffine h27 D w).R))

theorem originalConstants_square (a : K h27 D w) :
    originalOpenMap C.pi C.f (C.baseConstants a) = C.rootConstants a := by
  unfold baseConstants rootConstants
  simp only [RingHom.comp_apply, originalOpenMap_algebraMap, AlgHom.commutes]

/-- The tautological s1-root on this ACTUAL local root-cover ring. -/
def root : C.RootRing := C.presentation (AdjoinRoot.root _)

theorem root_pow : C.root^N = originalOpenMap C.pi C.f (C.s1 : C.BaseRing) := by
  have hr : (AdjoinRoot.root (Polynomial.X^N - Polynomial.C (C.s1 : C.BaseRing)))^N =
      AdjoinRoot.of _ (C.s1 : C.BaseRing) := by
    have h := AdjoinRoot.eval₂_root (Polynomial.X^N - Polynomial.C (C.s1 : C.BaseRing))
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero] using h
  rw [root, ← map_pow, hr, C.presentation_base]

theorem root_isUnit (hN : N ≠ 0) : IsUnit C.root := by
  apply (isUnit_pow_iff hN).mp
  rw [C.root_pow]
  exact C.s1.isUnit.map (originalOpenMap C.pi C.f)

/-- The unit is obtained from the PROVED s1-root relation. -/
def rootUnit (hN : N ≠ 0) : C.RootRingˣ := (C.root_isUnit hN).unit

theorem rootUnit_val (hN : N ≠ 0) : (C.rootUnit hN : C.RootRing) = C.root :=
  (C.root_isUnit hN).unit_spec

theorem rootUnit_pow (hN : N ≠ 0) : C.rootUnit hN ^ N =
    Units.map (originalOpenMap C.pi C.f).toMonoidHom C.s1 := by
  apply Units.ext
  simpa only [Units.val_pow_eq_pow_val, C.rootUnit_val, Units.coe_map,
    MonoidHom.coe_coe] using C.root_pow

/-- tau is the coefficient of the LINE-BUNDLE trivialization on the
chosen open. It is not confused with a point of the s1-root torsor. -/
def normalizedRoot (hN : N ≠ 0) (tau : C.BaseRingˣ) : C.RootRingˣ :=
  C.rootUnit hN / Units.map (originalOpenMap C.pi C.f).toMonoidHom tau

theorem normalizedRoot_pow (hN : N ≠ 0) (tau : C.BaseRingˣ) :
    C.normalizedRoot hN tau ^ N =
      Units.map (originalOpenMap C.pi C.f).toMonoidHom (C.s1 / tau^N) := by
  rw [normalizedRoot, div_pow, C.rootUnit_pow, ← map_pow, ← map_div]

/-- Universal-property lift on the actual root chart. The requested
root equation is algebraic, before any monodromy or Kummer class. -/
def lift {S : Type*} [CommRing S] (b : C.BaseRing →+* S) (r : S)
    (hr : r^N = b (C.s1 : C.BaseRing)) : C.RootRing →+* S :=
  (AdjoinRoot.lift b r (by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, hr, sub_self])).comp C.presentation.symm.toRingHom

theorem lift_base {S : Type*} [CommRing S] (b : C.BaseRing →+* S) (r : S)
    (hr : r^N = b (C.s1 : C.BaseRing)) (a : C.BaseRing) :
    C.lift b r hr (originalOpenMap C.pi C.f a) = b a := by
  rw [← C.presentation_base]
  simp only [lift, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.symm_apply_apply, AdjoinRoot.lift_of]

theorem lift_root {S : Type*} [CommRing S] (b : C.BaseRing →+* S) (r : S)
    (hr : r^N = b (C.s1 : C.BaseRing)) : C.lift b r hr C.root = r := by
  simp only [lift, root, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.symm_apply_apply, AdjoinRoot.lift_root]

/-- The true root-cover branch is unique once its base map and its
tautological root are fixed; no unrelated source map can be substituted. -/
theorem lift_unique {S : Type*} [CommRing S] (b : C.BaseRing →+* S) (r : S)
    (hr : r^N = b (C.s1 : C.BaseRing)) (e : C.RootRing →+* S)
    (he : ∀ a, e (originalOpenMap C.pi C.f a) = b a) (her : e C.root = r) :
    e = C.lift b r hr := by
  have h : e.comp C.presentation.toRingHom =
      (C.lift b r hr).comp C.presentation.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        C.presentation_base, C.lift_base] using he a
    · simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
        ← root, C.lift_root] using her
  ext a
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.apply_symm_apply] using
      congrArg (fun e : AdjoinRoot _ →+* S => e (C.presentation.symm a)) h

end OriginalRootChart

section NativeBranch

variable (h27 D w)

/-- The SAME original coefficient closure; radical-field constants of
the source chart need not be rational over the completion itself. -/
abbrev GeometricSeries :=
  (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))⟦X⟧

local instance nativePadicAlgebra : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w]
    (K h27 D w) := Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- Coefficient extension is the RETAINED original completion embedding. -/
def nativeGermEmbedding : (K h27 D w)⟦X⟧ →+* GeometricSeries h27 D w :=
  PowerSeries.map (ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ)
variable (C : OriginalRootChart (h27 := h27) (D := D) (w := w) D.ℓ)
  (t : C.BaseRingˣ) (b : C.BaseRing →+* GeometricSeries h27 D w)

/-- A genuine original geometric germ must extend the retained embedding
on K. The radical J_N constants are allowed their actual geometric
embedding into the SAME closure; they are not forced to lie in K. -/
def PreservesOriginalConstants : Prop := ∀ a : K h27 D w,
  b (C.baseConstants a) = PowerSeries.C
    (ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) a)

/-- The earlier local analytic comparison concerns the actual base
function s1/tau_ell^ell. It contains no source group/cohomology conclusion. -/
def IsOriginalThetaBaseGerm : Prop :=
  Units.map b.toMonoidHom (C.s1 / t^D.ℓ) =
    Units.map (nativeGermEmbedding h27 D w).toMonoidHom
      (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j)

variable (hbase : IsOriginalThetaBaseGerm h27 D w htwo hw hb z tau htau j C t b)

/-- The root needed by the actual chart is CONSTRUCTED using the already
proved marked reciprocal theta root; it is not an added unit-root input. -/
def tautologicalGerm : (GeometricSeries h27 D w)ˣ :=
  Units.map b.toMonoidHom t *
    (Units.map (nativeGermEmbedding h27 D w).toMonoidHom
      (nativeRootGerm h27 D htwo w hw hb z tau htau j))⁻¹

include hbase in
theorem tautologicalGerm_pow :
    tautologicalGerm h27 D w htwo hw hb z tau htau j C t b ^ D.ℓ =
      Units.map b.toMonoidHom C.s1 := by
  have he : Units.map b.toMonoidHom C.s1 /
      (Units.map b.toMonoidHom t)^D.ℓ =
      Units.map (nativeGermEmbedding h27 D w).toMonoidHom
        (nativeRelativeOddGermUnit h27 D htwo w hw hb z tau htau j) := by
    simpa only [IsOriginalThetaBaseGerm, map_div, map_pow] using hbase
  rw [tautologicalGerm, mul_pow, inv_pow, ← map_pow, nativeRootGerm_pow,
    map_inv, inv_inv]
  rw [← he]
  group

/-- The ring-map direction is FROM the actual root chart INTO the
original completed local ring (hence the opposite geometric direction).
It is constructed, not assumed to induce an arbitrary H-to-germ map. -/
def actualRootChartGerm : C.RootRing →+* GeometricSeries h27 D w :=
  C.lift b (tautologicalGerm h27 D w htwo hw hb z tau htau j C t b)
    (congrArg (fun u : (GeometricSeries h27 D w)ˣ => (u : GeometricSeries h27 D w))
      (tautologicalGerm_pow h27 D w htwo hw hb z tau htau j C t b hbase))

theorem actualRootChartGerm_base (a : C.BaseRing) :
    actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase
      (originalOpenMap C.pi C.f a) = b a := C.lift_base _ _ _ a

theorem actualRootChartGerm_root :
    actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase C.root =
      tautologicalGerm h27 D w htwo hw hb z tau htau j C t b := C.lift_root _ _ _

/-- The constructed actual branch retains the ORIGINAL constants square,
provided the earlier base germ is a germ over that original base. -/
theorem actualRootChartGerm_constants
    (hc : PreservesOriginalConstants h27 D w C b) (a : K h27 D w) :
    actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase (C.rootConstants a) =
      PowerSeries.C (ActualLocalFieldRealization.completionEmbedding
        (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) a) := by
  rw [← C.originalConstants_square, actualRootChartGerm_base]
  exact hc a

/-- The same-chart signed normalized root is EXACTLY the original
marked root germ; z, tau, label and common zero are unchanged. -/
theorem actualRootChartGerm_signedRoot :
    Units.map (actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase).toMonoidHom
      (C.normalizedRoot D.prime.ℓ_prime.ne_zero t)⁻¹ =
      Units.map (nativeGermEmbedding h27 D w).toMonoidHom
        (nativeRootGerm h27 D htwo w hw hb z tau htau j) := by
  have hr : Units.map
      (actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase).toMonoidHom
      (C.rootUnit D.prime.ℓ_prime.ne_zero) =
      tautologicalGerm h27 D w htwo hw hb z tau htau j C t b := by
    apply Units.ext
    change actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase
      (C.rootUnit D.prime.ℓ_prime.ne_zero : C.RootRing) = _
    rw [C.rootUnit_val, actualRootChartGerm_root]
  have hb' : Units.map
      (actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase).toMonoidHom
      (Units.map (originalOpenMap C.pi C.f).toMonoidHom t) = Units.map b.toMonoidHom t := by
    apply Units.ext
    exact actualRootChartGerm_base h27 D w htwo hw hb z tau htau j C t b hbase t
  rw [OriginalRootChart.normalizedRoot, map_inv, map_div, hr, hb', tautologicalGerm]
  group

/-- The residue mark is DERIVED from the already proved native germ,
not supplied independently at every finite Kummer level. -/
theorem actualRootChartGerm_mark :
    Units.map PowerSeries.constantCoeff.toMonoidHom
      (Units.map
        (actualRootChartGerm h27 D w htwo hw hb z tau htau j C t b hbase).toMonoidHom
        (C.normalizedRoot D.prime.ℓ_prime.ne_zero t)⁻¹) =
      Units.map (ActualLocalFieldRealization.completionEmbedding
        (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toMonoidHom (z.val^(j^2)) := by
  rw [actualRootChartGerm_signedRoot]
  apply Units.ext
  change PowerSeries.constantCoeff
      (PowerSeries.map (ActualLocalFieldRealization.completionEmbedding
        (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom
        (nativeRootGerm h27 D htwo w hw hb z tau htau j : (K h27 D w)⟦X⟧)) = _
  change ActualLocalFieldRealization.completionEmbedding
    (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)
    (PowerSeries.constantCoeff
      (nativeRootGerm h27 D htwo w hw hb z tau htau j : (K h27 D w)⟦X⟧)) = _
  exact congrArg (fun a : (K h27 D w)ˣ =>
    ActualLocalFieldRealization.completionEmbedding
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) (a : K h27 D w))
        (nativeRootGerm_value h27 D htwo w hw hb z tau htau j)

end NativeBranch
end Iut.SourceFaithful.LocalSourceBindingEtThRootChart

#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.originalOpenMap
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.originalOpenMap_algebraMap
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.originalConstants_square
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.root_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.root_isUnit
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.normalizedRoot_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.lift
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.OriginalRootChart.lift_unique
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.tautologicalGerm_pow
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.actualRootChartGerm
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.actualRootChartGerm_constants
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.actualRootChartGerm_signedRoot
#print axioms Iut.SourceFaithful.LocalSourceBindingEtThRootChart.actualRootChartGerm_mark
