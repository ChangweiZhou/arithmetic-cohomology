module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterKernelConstants
public import RequestProject.Archimedean.ThetaFamily.AbelCharacterRecovery
public import RequestProject.Archimedean.ThetaFamily.AbelCharacterLinearity

/-! Injectivity of the constructed real character class map follows from the
actual compact maximum and actual loop recovery, with no injection premise. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterInjectionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The constructed class map detects every actual real period character. -/
theorem abelCharacterDolbeaultMap_injective (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    Function.Injective (abelCharacterDolbeaultMap C σ hSmooth D p) := by
  intro χ ψ h
  have hz : abelCharacterDolbeaultClass C σ hSmooth D p (χ - ψ) = 0 := by
    change abelCharacterDolbeaultMap C σ hSmooth D p (χ - ψ) = 0
    rw [map_sub, h, sub_self]
  obtain ⟨c, hc⟩ := abelCharacterDolbeaultClass_zero_constants C σ hSmooth D p (χ - ψ) hz
  exact sub_eq_zero.mp (abelCharacter_eq_zero_of_transition_coboundary C σ hSmooth D p
    (χ - ψ) c hc)

/-- The actual comparison map, with its cover and partition constructed internally. -/
def abelPeriodCharacterH1Map (p : ComplexRationalPoint C σ) :
    (abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ) →ₗ[ℝ]
      (complexFibreLineDolbeaultComplex C σ hSmooth O).homology 1 :=
  abelCharacterDolbeaultMap C σ hSmooth (abelSmoothDiskCover C σ hSmooth) p

theorem abelPeriodCharacterH1Map_injective (p : ComplexRationalPoint C σ) :
    Function.Injective (abelPeriodCharacterH1Map C σ hSmooth p) :=
  abelCharacterDolbeaultMap_injective C σ hSmooth (abelSmoothDiskCover C σ hSmooth) p

end ArithCoh.Archimedean.ThetaFamily
