import FaltingsArakelovAdmissibleOmegaClosed
import FaltingsArakelovAdmissibleOmegaRegularity
import FaltingsArakelovVolumeJointRegularityProof03
import FaltingsArakelovBasePointFree

/-! # M4 (G05): current endpoint of the residue-metric admissibility

* `arakelovGreenDiagonalRegularization_holds`: the diagonal regularization of `log G` holds
  unconditionally (MDR + MJR), for every partition and smooth area density on a preconnected `X_σ`.
* `arakelovOmegaResidueMetric_omegaAdmissible_final`: the residue metric on `ω` is admissible for
  `μ_Ar`, given geometric irreducibility, `g ≥ 1`, and the two remaining named Props
  `ArakelovGreenBergmanIdentity` (MBerg) and `ArakelovGagaH1UnitFinrank` (GAGA in degree one).
  Base-point-freeness (MDol) and connectedness are derived from geometric irreducibility. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaFinalPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaFinalPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- **MDR, unconditional.** -/
theorem arakelovGreenDiagonalRegularization_holds
    (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)) :
    ArakelovGreenDiagonalRegularization C σ hSmooth P A hConnected :=
  arakelovGreenDiagonalRegularization_of_jointRegularity C σ hSmooth P A hConnected
    (arakelovGreenJointRegularity C.toProjectiveFlatRelativeCurve σ hSmooth P A hConnected)

variable (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)

/-- The Arakelov area density `μ_Ar` on `X_σ`, with base-point-freeness discharged. -/
abbrev arakelovMuAr : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) :=
  complexFibreArakelovAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C.toProjectiveFlatRelativeCurve σ
      hSmooth hGI hg)

/-- **M4, current endpoint.** -/
theorem arakelovOmegaResidueMetric_omegaAdmissible_final
    (hBerg : ArakelovGreenBergmanIdentity C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI))
    (hG : ArakelovGagaH1UnitFinrank C σ hSmooth) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P (arakelovMuAr C σ hSmooth hGI hg)
      (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)).OmegaAdmissible :=
  arakelovOmegaResidueMetric_omegaAdmissible_of_gaga C σ hSmooth P
    (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve σ hSmooth hGI)
    (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred C.toProjectiveFlatRelativeCurve σ
      hSmooth hGI hg)
    (arakelovGreenDiagonalRegularization_holds C σ hSmooth P _ _) hBerg hG

end ArithCoh.Faltings.RiemannRochConstruction
