import GateAFiniteThetaNativeBaseProperties
import GateAFiniteThetaNormalizationFieldSquare

/-! SOURCE ONLY. Trace-dual finiteness for the normalization in the SAME
constructed source fraction field. SourcePsiOpen is not asserted integral or
finite over nativeR. The field-square theorem identifies this algebra with
the literal source-open composite; it is not an extra hypothesis. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaActualFiniteNormalization
open WeierstrassCurve Polynomial Iut.Anabelian.Genuine
open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open GateAFiniteThetaDivisionSourceLift GateAFiniteThetaCoordinateEvaluation
open GateAFiniteThetaOriginalCoordinateAssembly GateAFiniteThetaSourceFieldFiniteness
open GateAFiniteThetaNativeBaseProperties
open GateAFiniteThetaNativeSourceOpen GateAFiniteThetaSourceOpenField
open GateAFiniteThetaNormalizationFieldSquare
variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w)) (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
abbrev sourceWitness := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
abbrev nativeRing := (nativeAffine h27 D w).R
abbrev nativeField := geomField (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
abbrev sourceZero := Localization.Away (sourceWitness h27 D htwo w hw hb z tau htau).denominator
abbrev sourceField := FractionRing (sourceZero h27 D htwo w hw hb z tau htau)

/-- No finite-extension or native-model hypothesis is supplied. Finiteness
comes from the actual source curve field and transcendental native xG, and
normality/noetherianity from the original native coordinate equivalence. -/
theorem actualNormalization_finite :
    let C := divisionSourceParameter h27 D htwo w hb
    letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
    letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
    let Φ := nativeSourceFieldMap (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
    letI : Algebra (nativeRing h27 D w) (nativeField h27 D w) := nativeFractionAlgebra h27 D w
    letI : Algebra (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := Φ.toRingHom.toAlgebra
    letI : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (Φ.toRingHom.comp (algebraMap (nativeRing h27 D w) (nativeField h27 D w))).toAlgebra
    Module.Finite (nativeRing h27 D w) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau)) := by
  let C := divisionSourceParameter h27 D htwo w hb
  letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
  letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
  let Φ := nativeSourceFieldMap (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
  letI : Algebra (nativeRing h27 D w) (nativeField h27 D w) := nativeFractionAlgebra h27 D w
  letI : Algebra (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := Φ.toRingHom.toAlgebra
  letI : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (Φ.toRingHom.comp (algebraMap (nativeRing h27 D w) (nativeField h27 D w))).toAlgebra
  letI : IsScalarTower (nativeRing h27 D w) (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsDomain (nativeRing h27 D w) := nativeBase_isDomain h27 D w
  letI : IsIntegrallyClosed (nativeRing h27 D w) := nativeBase_isIntegrallyClosed h27 D w
  letI : IsNoetherianRing (nativeRing h27 D w) := nativeBase_isNoetherianRing h27 D w
  letI : IsFractionRing (nativeRing h27 D w) (nativeField h27 D w) := nativeBase_isFractionRing h27 D w
  letI : Module.Finite (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) :=
    actualNativeSourceField_finite h27 D htwo w hw hb z tau htau
  letI : Algebra.IsSeparable (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := inferInstance
  exact IsIntegralClosure.finite (nativeRing h27 D w) (nativeField h27 D w) (sourceField h27 D htwo w hw hb z tau htau) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau))


/-- Transport finiteness to the LITERAL beta→source-open→source-field algebra
used by ActualNormalizationMap. Equality of the two algebras is proved from
the original field square, so the normalization here is exactly the same B. -/
theorem actualNormalization_literal_finite :
    let C := divisionSourceParameter h27 D htwo w hb
    letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
    letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
    let qne := originalPuncture_ne_zero (localCurve h27 D w).E
      (localCurve h27 D w).level (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
    let jS := punctureFieldMap (localCurve h27 D w).E
      (localCurve h27 D w).level (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap qne
    let beta := nativeSourceOpenMap h27 D w (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
    letI : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (jS.toRingHom.comp beta.toRingHom).toAlgebra
    Module.Finite (nativeRing h27 D w) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau)) := by
  let C := divisionSourceParameter h27 D htwo w hb
  letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
  letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
  let qne := originalPuncture_ne_zero (localCurve h27 D w).E
    (localCurve h27 D w).level (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
  let jS := punctureFieldMap (localCurve h27 D w).E
    (localCurve h27 D w).level (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap qne
  let beta := nativeSourceOpenMap h27 D w (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
  let Φ := nativeSourceFieldMap (localCurve h27 D w).E (localCurve h27 D w).level
    (localCurve h27 D w).M (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
  letI : Algebra (nativeRing h27 D w) (nativeField h27 D w) := nativeFractionAlgebra h27 D w
  let viaField : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (Φ.toRingHom.comp (algebraMap (nativeRing h27 D w) (nativeField h27 D w))).toAlgebra
  let literal : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (jS.toRingHom.comp beta.toRingHom).toAlgebra
  have hAlgebra : viaField = literal := by
    apply Algebra.algebra_ext
    intro r
    exact nativeSourceFieldMap_square h27 D w (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective r
  let FiniteNormalization : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) → Prop := fun a =>
    letI := a
    Module.Finite (nativeRing h27 D w) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau))
  have hFinite : FiniteNormalization viaField :=
    actualNormalization_finite h27 D htwo w hw hb z tau htau
  change FiniteNormalization literal
  exact hAlgebra ▸ hFinite

end Iut.SourceFaithful.GateAFiniteThetaActualFiniteNormalization
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualFiniteNormalization.actualNormalization_finite

#print axioms Iut.SourceFaithful.GateAFiniteThetaActualFiniteNormalization.actualNormalization_literal_finite
