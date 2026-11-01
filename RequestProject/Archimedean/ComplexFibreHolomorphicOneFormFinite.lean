module

public import RequestProject.Archimedean.ComplexFibreComplementaryFiniteDimensional
public import RequestProject.Archimedean.ComplexFibreIntrinsicHolomorphicFormPairing
public import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition

/-! Finite-dimensionality of the actual holomorphic differential carrier.
The existing Hodge/Serre theorem is used with a constructed auxiliary partition
and area and the canonical unit metric. Those auxiliary data are absent from
the resulting carrier and finite-dimensionality instance. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- Finiteness is proved for the actual analytic differential carrier, with
no supplied partition, area, line metric, or finite-dimensional premise. -/
instance complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional :
    FiniteDimensional ℂ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) := by
  let P := complexFibreCanonicalUnitPartition C σ hSmooth
  let A := complexFibreSmoothAreaDensityOfPartition C σ hSmooth O P
  letI : FiniteDimensional ℂ
      (ComplexFibreComplementaryHolomorphicSections C σ hSmooth O) :=
    complexFibreComplementaryHolomorphic_finiteDimensional C σ hSmooth O P A
      (complexFibreCanonicalUnitMetric C σ hSmooth)
  exact Module.Finite.equiv (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth)

instance complexFibreHolomorphicOneFormEnergySection_finiteDimensional
    (P : ComplexFibreFiniteFramePartition C σ hSmooth O) :
    FiniteDimensional ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :=
  Module.Finite.equiv (complexFibreHolomorphicOneFormEnergySectionOfForms C σ hSmooth P)

end ArithCoh.Archimedean
