import FaltingsArakelovAdmissibleOmega
import FaltingsArakelovAdmissibleOmegaFrameChart
import FaltingsArakelovAdmissibleOmegaGenus

/-! # M4 (G05): the residue-metric admissibility without the frame–chart Prop

`ArakelovOmegaFrameChartCompatible` is proved (`arakelovOmegaFrameChartCompatible_holds`,
rr/FaltingsArakelovAdmissibleOmegaFrameChart.lean), so it is dropped from the hypotheses.
Remaining hypotheses: `hbpf` (input of μ_Ar), the research-scale Props
`ArakelovGreenDiagonalRegularization` and `ArakelovGreenBergmanIdentity`, and, for the d2 form
only, `ArakelovOmegaGenusComparison`. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaClosedPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaClosedPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C.toProjectiveFlatRelativeCurve σ hSmooth)

/-- **M4, d6 form**, conditional only on `hbpf`, `ArakelovGreenDiagonalRegularization` and
`ArakelovGreenBergmanIdentity`. -/
theorem arakelovOmegaResidueMetric_framed_admissibleOfDegree'
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected) :
    ((ArakelovOmegaMetric.residueMetric C σ hSmooth P
        (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
        hConnected).framed C σ hSmooth P
        (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
        hConnected).AdmissibleOfDegree P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
      ((2 * (complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth : ℝ) - 2) *
        Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve σ hSmooth
          (SheafOfModules.unit C.X.ringCatSheaf) P
          (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)) univ) :=
  arakelovOmegaResidueMetric_framed_admissibleOfDegree C σ hSmooth P hConnected hbpf hReg hBerg
    (arakelovOmegaFrameChartCompatible_holds C σ hSmooth)

/-- **M4, d2 form**, conditional on `hbpf`, `ArakelovGreenDiagonalRegularization`,
`ArakelovGreenBergmanIdentity` and `ArakelovOmegaGenusComparison`. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible'
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected)
    (hgenus : ArakelovOmegaGenusComparison C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
      hConnected).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible C σ hSmooth P hConnected hbpf hReg hBerg
    (arakelovOmegaFrameChartCompatible_holds C σ hSmooth) hgenus

/-- **M4, d2 form**, with the genus comparison reduced to GAGA in degree one: conditional on
`hbpf`, `ArakelovGreenDiagonalRegularization`, `ArakelovGreenBergmanIdentity` and
`ArakelovGagaH1UnitFinrank`. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_gaga
    (hReg : ArakelovGreenDiagonalRegularization C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected)
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf) hConnected)
    (hG : ArakelovGagaH1UnitFinrank C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P
      (complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth hbpf)
      hConnected).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible' C σ hSmooth P hConnected hbpf hReg hBerg
    (arakelovOmegaGenusComparison_of_gagaH1 C σ hSmooth hG)

end ArithCoh.Faltings.RiemannRochConstruction
