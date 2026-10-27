import GateAFiniteThetaSourceOpenNormal
import GateAFiniteThetaSourceOpenField
import GateAFiniteThetaNativeResidueSquare
import Iut.SourceFaithful.Algebra.EllipticCoverBridge

/-! SOURCE ONLY. The normalization is formed in the fraction field of the SAME
constructed source curve. One canonical map into the exact Psi pullback is
used for every marked evaluator. This constructs neither a finite-etale model
nor the original graph/deck/TempObj comparison. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaActualNormalizationMap
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open TateCurvesTheta NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualInitialThetaGaussianPilot ActualOriginalThetaResidueConstruction
open ActualOriginalThetaResidueLocal
open GateAFiniteThetaCoordinateEvaluation GateAFiniteThetaDivisionSourceLift
open GateAFiniteThetaOriginalCoordinateAssembly GateAFiniteThetaNativeSourceOpen
open GateAFiniteThetaSourceOpenNormal GateAFiniteThetaSourceOpenField
open GateAFiniteThetaNativeResidueSquare GateAFiniteThetaMarkedPsiTransport
attribute [local instance low] Classical.propDecidable
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad)
  (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
abbrev sourceWitness := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
abbrev nativeCurve := (localCurve h27 D w).E
abbrev nativeLevel := (localCurve h27 D w).level
abbrev nativeRing := (nativeAffine h27 D w).R
abbrev sourceZero := Localization.Away (sourceWitness h27 D htwo w hw hb z tau htau).denominator
abbrev sourcePsi := SourcePuncturedRing (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
abbrev sourceField := FractionRing (sourceZero h27 D htwo w hw hb z tau htau)

/-- Every label uses the SAME constructed original coordinate map, rather
than a new existential witness selected independently at each label. -/
theorem actualWitness_markedEvaluation (j : ℕ) :
    MarkedEvaluation (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
      (ptX (evaluationPoint h27 D htwo w hw z j))
      (ptY (evaluationPoint h27 D htwo w hw z j)) := by
  obtain ⟨e,hx,hy⟩ := (sourceWitness h27 D htwo w hw hb z tau htau).markedEvaluations j
  have hP := GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_modelCoordinates
    h27 D htwo w hw hb z tau htau j
  exact liftMarkedEvaluation (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap e _ _
    (hx.trans hP.1.symm) (hy.trans hP.2.symm)
    (GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_avoids_nativePsi
      h27 D htwo w hw z j)

/-- Concrete normalization map and its all-label residue restriction. The
normality and fraction-field instances in the conclusion are DERIVED, and
nativeR acts on (sourceField h27 D htwo w hw hb z tau htau) by the literal composite through the same source open. -/
theorem exists_actualNormalizationMarkedSquare :
    let C := divisionSourceParameter h27 D htwo w hb
    letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
    letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
    let qne := originalPuncture_ne_zero (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
    let jS := punctureFieldMap (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap qne
    let beta := nativeSourceOpenMap h27 D w (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
    letI : Algebra (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau) := jS.toRingHom.toAlgebra
    letI : Algebra (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) := beta.toRingHom.toAlgebra
    letI : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (jS.toRingHom.comp beta.toRingHom).toAlgebra
    ∃ t : integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) →ₐ[(nativeRing h27 D w)] (sourcePsi h27 D htwo w hw hb z tau htau),
      Function.Injective t ∧ ∀ j : ℕ, ∃ e : (sourcePsi h27 D htwo w hw hb z tau htau) →ₐ[K h27 D w] K h27 D w,
        ∀ r : (nativeRing h27 D w),
        e (t (algebraMap (nativeRing h27 D w) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau)) r)) =
          (nativeEvaluation h27 D w htwo hw z j
            (originalPointResidue h27 D w htwo hw z j)).1 r := by
  let C := divisionSourceParameter h27 D htwo w hb
  letI := C.tateCurve_isElliptic (show (12 : K h27 D w) ≠ 0 by norm_num)
  letI : IsDomain (sourceZero h27 D htwo w hw hb z tau htau) := IsLocalization.Away.isDomain _ (sourceWitness h27 D htwo w hw hb z tau htau).denominator_ne_zero
  let qne := originalPuncture_ne_zero (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap_injective
  let jS := punctureFieldMap (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap qne
  let beta := nativeSourceOpenMap h27 D w (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap
  letI : Algebra (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau) := jS.toRingHom.toAlgebra
  letI : Algebra (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) := beta.toRingHom.toAlgebra
  letI : Algebra (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau) := (jS.toRingHom.comp beta.toRingHom).toAlgebra
  letI : IsScalarTower (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsFractionRing (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau) := punctureFieldMap_fractionRing (nativeCurve h27 D w) (nativeLevel h27 D w) (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap qne
  letI : IsIntegrallyClosed (sourcePsi h27 D htwo w hw hb z tau htau) :=
    actualSourcePsi_integrallyClosed h27 D htwo w hw hb z tau htau
  let t := GateAKernels.EllipticCoverBridge.toS (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau)
  refine ⟨t,GateAKernels.EllipticCoverBridge.toS_injective (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau),fun j => ?_⟩
  obtain ⟨e,hx,hy⟩ := actualWitness_markedEvaluation h27 D htwo w hw hb z tau htau j
  refine ⟨e,fun r => ?_⟩
  have ht := GateAKernels.EllipticCoverBridge.toS_algebraMap (nativeRing h27 D w) (sourcePsi h27 D htwo w hw hb z tau htau) (sourceField h27 D htwo w hw hb z tau htau) r
  change e (t (algebraMap (nativeRing h27 D w) (integralClosure (nativeRing h27 D w) (sourceField h27 D htwo w hw hb z tau htau)) r)) = _
  rw [ht]
  exact native_sourceEvaluation_eq_originalResidue h27 D htwo w hw z
    (sourceWitness h27 D htwo w hw hb z tau htau).coordinateMap e j hx hy r

end Iut.SourceFaithful.GateAFiniteThetaActualNormalizationMap
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualNormalizationMap.actualWitness_markedEvaluation
#print axioms Iut.SourceFaithful.GateAFiniteThetaActualNormalizationMap.exists_actualNormalizationMarkedSquare
