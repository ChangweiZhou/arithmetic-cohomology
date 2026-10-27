import GateAFiniteThetaMarkedPsiTransport
import GateAFiniteThetaOriginalCoordinateAssembly

/-! Actual final marked-source consumer. The SAME constructed witness is retained;
no extra source map, model identification or residue square is an input. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open TateCurvesTheta NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open GateATateModel GateAFiniteThetaDivisionSourceLift
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualInitialThetaGaussianPilot GateAFiniteThetaNativeSourceOpen
open GateAFiniteThetaMarkedPsiTransport
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)

include hw hb z tau htau in
/-- Assemble the SAME common-zero native source open with actual evaluations
at EVERY original marked point. Original x/y and PsiSq nonvanishing are
proved, not supplied. This remains an algebraic point realization, not an
identification with the original formal model/TempObj/markedGamma. -/
theorem exists_actualNativeMarkedSourceOpen :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (GateAFiniteThetaCoordinateEvaluation.Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w]
        Localization.Away d, Function.Injective g ∧
        ∃ f : (nativeAffine h27 D w).R →ₐ[K h27 D w]
          SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g,
          Function.Injective f ∧ ∀ j : ℕ,
          MarkedEvaluation (localCurve h27 D w).E (localCurve h27 D w).level g
            (ptX (evaluationPoint h27 D htwo w hw z j))
            (ptY (evaluationPoint h27 D htwo w hw z j)) := by
  let W := actualOriginalCoordinateWitness h27 D htwo w hw hb z tau htau
  let d := W.denominator
  have hd : d ≠ 0 := W.denominator_ne_zero
  let g := W.coordinateMap
  have hg : Function.Injective g := W.coordinateMap_injective
  have hmark := W.markedEvaluations
  have hf : Function.Injective (nativeSourceOpenMap h27 D w g) :=
    nativeSourceOpenMap_injective h27 D w g hg
  refine ⟨d,hd,g,hg,nativeSourceOpenMap h27 D w g,hf,?_⟩
  intro j
  obtain ⟨e,hx,hy⟩ := hmark j
  have hP := GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_modelCoordinates
    h27 D htwo w hw hb z tau htau j
  have hxP : e (g (GateAKernels.TateFraction.xGen (localCurve h27 D w).E)) =
      ptX (evaluationPoint h27 D htwo w hw z j) := hx.trans hP.1.symm
  have hyP : e (g (GateAKernels.TateFraction.yGen (localCurve h27 D w).E)) =
      ptY (evaluationPoint h27 D htwo w hw z j) := hy.trans hP.2.symm
  exact liftMarkedEvaluation (localCurve h27 D w).E (localCurve h27 D w).level
    g e _ _ hxP hyP
    (GateAFiniteThetaOriginalMarkedPower.original_evaluationPoint_avoids_nativePsi
      h27 D htwo w hw z j)

end Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly
#print axioms Iut.SourceFaithful.GateAFiniteThetaOriginalCoordinateAssembly.exists_actualNativeMarkedSourceOpen
