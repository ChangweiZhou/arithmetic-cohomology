import GateAFiniteThetaSourceFiniteType
import GateAFiniteThetaOriginalCoordinateAssembly
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! SOURCE ONLY. Finiteness in the ACTUAL constructed source fraction field,
not integrality/finiteness of the punctured coordinate ring or a model comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness
open WeierstrassCurve Polynomial Algebra Iut.Anabelian.Genuine
open GateAFiniteThetaSourceFiniteType GateAFiniteThetaOriginalCoordinateAssembly
universe u

section CurveField
variable {k : Type u} [Field k] (C : WeierstrassCurve k) [C.IsElliptic]

theorem sourceFraction_trdeg_one (d : C.toAffine.CoordinateRing) (hd : d ≠ 0) :
    trdeg k (FractionRing (Localization.Away d)) = 1 := by
  let A := C.toAffine.CoordinateRing
  let S := Localization.Away d
  let L := FractionRing S
  letI : IsDomain S := IsLocalization.Away.isDomain _ hd
  letI : Module.Free k[X] A := Module.Free.of_basis (Affine.CoordinateRing.basis C.toAffine)
  letI : Module.Finite k[X] A := Module.Finite.of_basis (Affine.CoordinateRing.basis C.toAffine)
  letI : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective A S).mpr
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hd))
  letI : FaithfulSMul k[X] S := FaithfulSMul.trans k[X] A S
  letI : FaithfulSMul k[X] L := FaithfulSMul.trans k[X] S L
  letI : Algebra.IsAlgebraic A S := IsLocalization.isAlgebraic S (Submonoid.powers d)
  letI : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  letI : Algebra.IsAlgebraic k[X] S := Algebra.IsAlgebraic.trans k[X] A S
  letI : Algebra.IsAlgebraic k[X] L := Algebra.IsAlgebraic.trans k[X] S L
  have ht := trdeg_add_eq k k[X] L
  simpa only [Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero] using ht.symm
end CurveField

/-- A nonconstant embedded field inside an essentially finite-type curve field
has finite extension. The actual application below discharges these inputs. -/
theorem finite_of_trdeg_one (k F L : Type u) [Field k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [Algebra.EssFiniteType k L] [Algebra.Transcendental k F]
    (hL : trdeg k L = 1) : Module.Finite F L := by
  have ha : 1 ≤ trdeg k F := Cardinal.one_le_iff_ne_zero.mpr (trdeg_pos k F).ne'
  have ht := trdeg_add_eq k F L
  rw [hL] at ht
  have hz : trdeg F L = 0 := by
    by_contra hne
    have hb : 1 ≤ trdeg F L := Cardinal.one_le_iff_ne_zero.mpr hne
    have htwo : (2 : Cardinal) ≤ trdeg k F + trdeg F L := by
      simpa using add_le_add ha hb
    rw [ht] at htwo
    exact (by norm_num : ¬ (2 : Cardinal) ≤ 1) htwo
  letI : Algebra.IsAlgebraic F L := trdeg_eq_zero_iff.mp hz
  letI : Algebra.EssFiniteType F L := Algebra.EssFiniteType.of_comp k F L
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

section OriginalField
variable {k : Type u} [Field k] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic] (n : ℕ) (M : AddSubgroup E.toAffine.Point)

theorem nativeGeomField_transcendental : Algebra.Transcendental k (geomField E n M) := by
  let x : geomField E n M := ⟨xG E,(xG_yG_mem_geomField E n M).1⟩
  refine ⟨⟨x,fun hx => ?_⟩⟩
  exact transcendental_xG E (hx.algHom ((geomField E n M).val.restrictScalars k))

/-- SAME original marked field map as the accepted coordinate witness. -/
def nativeSourceFieldMap {R : Type u} [CommRing R] [IsDomain R] [Algebra k R]
    (g : E.toAffine.CoordinateRing →ₐ[k] R) (hg : Function.Injective g) :
    geomField E n M →ₐ[k] FractionRing R :=
  (coordinateFieldMap E n g hg).comp
    ((IntermediateField.inclusion (geomField_le_QFieldX E n M)).restrictScalars k)
end OriginalField

open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaDivisionSourceLift GateAFiniteThetaCoordinateEvaluation
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w)) (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

/-- The original native invariant field embeds with FINITE extension in the
fraction field of the SAME actual common-zero witness; no g/field inclusion is supplied. -/
theorem actualNativeSourceField_finite :
    let C := divisionSourceParameter h27 D htwo w hb
    letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
    let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
    letI := IsLocalization.Away.isDomain (Localization.Away W.denominator) W.denominator_ne_zero
    let Φ := nativeSourceFieldMap (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M W.coordinateMap W.coordinateMap_injective
    letI := Φ.toRingHom.toAlgebra
    Module.Finite (geomField (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M) (FractionRing (Localization.Away W.denominator)) := by
  let C := divisionSourceParameter h27 D htwo w hb
  letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
  let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
  let S := Localization.Away W.denominator
  let L := FractionRing S
  let F := geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
  letI : IsDomain S := IsLocalization.Away.isDomain _ W.denominator_ne_zero
  let Φ : F →ₐ[K h27 D w] L := nativeSourceFieldMap (localCurve h27 D w).E
    (localCurve h27 D w).level (localCurve h27 D w).M W.coordinateMap W.coordinateMap_injective
  letI : Algebra F L := Φ.toRingHom.toAlgebra
  letI : IsScalarTower (K h27 D w) F L := IsScalarTower.of_algebraMap_eq fun a => (Φ.commutes a).symm
  letI : Algebra.EssFiniteType (K h27 D w) L :=
    actualSourceFractionField_essFiniteType h27 D htwo w hb W.denominator
  letI : Algebra.Transcendental (K h27 D w) F := nativeGeomField_transcendental
    (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
  exact finite_of_trdeg_one (K h27 D w) F L
    (sourceFraction_trdeg_one (divisionSourceParameter h27 D htwo w hb).tateCurve
      W.denominator W.denominator_ne_zero)

end Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness.sourceFraction_trdeg_one
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness.finite_of_trdeg_one
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness.nativeGeomField_transcendental
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness.nativeSourceFieldMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaSourceFieldFiniteness.actualNativeSourceField_finite
