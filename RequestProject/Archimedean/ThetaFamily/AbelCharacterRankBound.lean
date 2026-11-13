module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterInjection
public import RequestProject.Archimedean.ThetaFamily.AbelDolbeaultDimension

/-! The proved actual character injection and actual Hodge dimension comparison
bound the real dimension of all integer-linear real period characters. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterRankTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
variable [ConnectedSpace (ComplexRationalPoint C σ)]

theorem abelPeriodCharacters_finiteDimensional (p : ComplexRationalPoint C σ) :
    FiniteDimensional ℝ (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) := by
  letI := abelUnitDolbeaultH1_finiteDimensional C σ hSmooth
  exact FiniteDimensional.of_injective (abelPeriodCharacterH1Map C σ hSmooth p)
    (abelPeriodCharacterH1Map_injective C σ hSmooth p)

theorem abelPeriodCharacters_finrank_le (p : ComplexRationalPoint C σ) :
    Module.finrank ℝ (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) ≤
      Module.finrank ℝ (ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ) := by
  letI := abelUnitDolbeaultH1_finiteDimensional C σ hSmooth
  exact (LinearMap.finrank_le_finrank_of_injective
    (abelPeriodCharacterH1Map_injective C σ hSmooth p)).trans_eq
      (abelUnitDolbeaultH1_real_finrank_eq_dualForms C σ hSmooth)

end ArithCoh.Archimedean.ThetaFamily
