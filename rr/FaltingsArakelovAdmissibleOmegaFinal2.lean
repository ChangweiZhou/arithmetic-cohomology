import FaltingsArakelovAdmissibleOmegaFinal
import FaltingsArakelovAdmissibleOmegaBergmanProof

/-! # M4 (G05): the Bergman identity discharged

`ArakelovGreenBergmanIdentity` holds for every partition and smooth area density on a preconnected
`X_σ` (MBerg from MJR). Hence the residue metric on `ω` is admissible for `μ_Ar` given geometric
irreducibility, `g ≥ 1`, and GAGA in degree one (`ArakelovGagaH1UnitFinrank`) only. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaFinal2PointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaFinal2PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- **MBerg, unconditional.** -/
theorem arakelovGreenBergmanIdentity_holds
    (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)) :
    ArakelovGreenBergmanIdentity C σ hSmooth P A hConnected :=
  arakelovGreenBergmanIdentity_of_jointRegularity
    (arakelovGreenJointRegularity C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected)

variable (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)

/-- **M4, current endpoint**: only GAGA in degree one remains. -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_of_gagaOnly
    (hG : ArakelovGagaH1UnitFinrank C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_final C σ hSmooth P hGI hg
    (arakelovGreenBergmanIdentity_holds C σ hSmooth P _ _) hG

end ArithCoh.Faltings.RiemannRochConstruction
