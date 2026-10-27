import GateAFiniteThetaNormalizationPointSquare
import GateAFiniteThetaNormalizationResidue
import GateAFiniteThetaOriginalMarkedSourceOpen

/-! SOURCE ONLY. Derived algebraic residue square for the SAME constructed
source g and ORIGINAL nativeR/pointResidue. No comparison square is an input
to the final existence theorem. The original r-node/formal model/graph cover
and TempObj/markedGamma identification remain separate, unproved obligations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare
attribute [local instance low] Classical.propDecidable
open WeierstrassCurve Polynomial Iut.Anabelian Iut.Anabelian.Genuine
open ActualOriginalThetaDivisionChartField ActualOriginalThetaDivisionChartIntegral
open ActualOriginalThetaDivisionChartIso ActualOriginalThetaDivisionChartResidue
open GateAFiniteThetaNativeSourceOpen GateAFiniteThetaNormalizationResidue

open TateCurvesTheta GateATateModel NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes ActualOriginalThetaQEvaluationPoints
open ActualInitialThetaGaussianPilot ActualOriginalThetaResidueLocal
open ActualOriginalThetaResidueConstruction GateAFiniteThetaDivisionSourceLift
open GateANativeMultiplicationChartBridge
open GateAFiniteThetaOriginalCoordinateAssembly GateAFiniteThetaCoordinateEvaluation
variable (h27 : AffOrbicurve.CanLift27.{0})
  (D : Iut.SourceFaithful.ThetaData h27) (htwo : Iut.TwoTorsionRational D)
  (w : Index h27 D) (hw : w ∈ D.VBad)
  (z : rootFiber D htwo (D.V.sectFin w))

/-- Equality on ALL original native functions with the EXISTING constructed
residue S, not just matching scalar x/y at a newly selected point. -/
theorem native_sourceEvaluation_eq_originalResidue
    {R : Type*} [CommRing R] [Algebra (K h27 D w) R]
    (g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w] R)
    (e : SourcePuncturedRing (localCurve h27 D w).E (localCurve h27 D w).level g →ₐ[K h27 D w] K h27 D w)
    (j : ℕ)
    (hx : e (algebraMap R _ (g (GateAKernels.TateFraction.xGen (localCurve h27 D w).E))) =
      ptX (evaluationPoint h27 D htwo w hw z j))
    (hy : e (algebraMap R _ (g (GateAKernels.TateFraction.yGen (localCurve h27 D w).E))) =
      ptY (evaluationPoint h27 D htwo w hw z j))
    (r : (nativeAffine h27 D w).R) :
    e (nativeSourceOpenMap h27 D w g r) =
      (nativeEvaluation h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j)).1 r := by
  let W := (localCurve h27 D w).E
  let n := (localCurve h27 D w).level
  let P := evaluationPoint h27 D htwo w hw z j
  have hN : effLevel n • P ≠ 0 := by
    rw [effLevel_local_level h27 D w hw]
    exact ell_smul_evaluationPoint_ne_zero h27 D w htwo hw z j
  have hmap := sourceNormalizationEvaluation_eq_point W n g e P hN hx hy
  have hres (a : ActualOriginalThetaResidueLocal.DivisionRing h27 D w) :
      divisionEvaluation h27 D w htwo hw z j
        (originalPointResidue h27 D w htwo hw z j) a =
      pointNormalizationEvaluation W n P hN (toNorm W n a) := by
    change (pointResidueOfPoint W n P hN).1.2.1
      (Ideal.Quotient.mk (pointResidueOfPoint W n P hN).1.1 a) = _
    exact constructed_residue_evaluation W n P hN a
  change e (nativeSourceOpenMap h27 D w g r) =
    divisionEvaluation h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j) (nativeToDivision h27 D w r)
  rw [hres]
  have hc := sourceNormalizationEvaluation_chart W n g e (nativeToMultiplicationChart h27 D w r)
  rw [nativeChart_value] at hc
  exact hc.symm.trans (AlgHom.congr_fun hmap (toNorm W n (nativeToDivision h27 D w r)))

variable (hb : Iut.IsBadK D (D.V.sectFin w))
  (tau : (K h27 D w)ˣ) (htau : tau^2 = -1)
include hw z tau htau in
/-- Actual assembled source/native residue square, with ONE common g and
EVERY original j. No supplied g, embedding, model-equivalence or residue-square
premise appears; all such data are constructed from the original coefficients. -/
theorem exists_actualNativeResidueSquare :
    ∃ d : WeierstrassCurve.Affine.CoordinateRing (Curve (divisionSourceParameter h27 D htwo w hb)),
      d ≠ 0 ∧ ∃ g : (localCurve h27 D w).E.toAffine.CoordinateRing →ₐ[K h27 D w]
        Localization.Away d, Function.Injective g ∧ ∀ j : ℕ,
        ∃ e : SourcePuncturedRing (localCurve h27 D w).E
          (localCurve h27 D w).level g →ₐ[K h27 D w] K h27 D w,
          ∀ r : (nativeAffine h27 D w).R,
          e (nativeSourceOpenMap h27 D w g r) =
            (nativeEvaluation h27 D w htwo hw z j
              (originalPointResidue h27 D w htwo hw z j)).1 r := by
  obtain ⟨d,hd,g,hg,f,hf,hmarks⟩ :=
    exists_actualNativeMarkedSourceOpen h27 D htwo w hw hb z tau htau
  refine ⟨d,hd,g,hg,fun j => ?_⟩
  obtain ⟨e,hx,hy⟩ := hmarks j
  exact ⟨e,native_sourceEvaluation_eq_originalResidue h27 D htwo w hw z g e j hx hy⟩

end Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare.native_sourceEvaluation_eq_originalResidue
#print axioms Iut.SourceFaithful.GateAFiniteThetaNativeResidueSquare.exists_actualNativeResidueSquare
