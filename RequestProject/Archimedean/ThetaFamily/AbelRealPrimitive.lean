module

public import RequestProject.Archimedean.ThetaFamily.AbelLoopPeriods

/-!
# Actual real primitive from vanishing real loop periods

Connectedness is an explicit geometric hypothesis on the original analytic
point space. Its already constructed complex atlas gives local path
connectedness, hence paths between every two points. The primitive is chosen
by actual path integration; the proved concatenation and reversal laws make
its real value independent of that choice when the actual real periods vanish.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelRealPrimitivePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Vanishing real periods gives actual real path independence. -/
theorem realAbelPathIntegral_eq_of_zero_periods
    (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    {q : ComplexRationalPoint C σ} (γ δ : Path p q) :
    (abelPathIntegral C σ hSmooth γ ω).re =
      (abelPathIntegral C σ hSmooth δ ω).re := by
  have h := hperiod (γ.trans δ.symm)
  rw [abelPathIntegral_trans, abelPathIntegral_symm] at h
  simpa only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply, Complex.sub_re, Complex.add_re, Complex.neg_re,
    ← sub_eq_add_neg, sub_eq_zero] using h

variable [ConnectedSpace (ComplexRationalPoint C σ)]

include hSmooth in
/-- The actual complex atlas upgrades the explicit connectedness assumption. -/
theorem connectedComplexFibre_pathConnectedSpace :
    PathConnectedSpace (ComplexRationalPoint C σ) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI : LocPathConnectedSpace (ComplexRationalPoint C σ) :=
    ChartedSpace.locPathConnectedSpace ℂ (ComplexRationalPoint C σ)
  exact PathConnectedSpace.of_locPathConnectedSpace

/-- The real part of the actual integral along a chosen path from the base point. -/
def abelRealPrimitive (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (q : ComplexRationalPoint C σ) : ℝ :=
  letI := connectedComplexFibre_pathConnectedSpace C σ hSmooth
  (abelPathIntegral C σ hSmooth (PathConnectedSpace.somePath p q) ω).re

/-- With vanishing real loop periods, every actual path computes this value. -/
theorem abelRealPrimitive_eq_of_path (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    {q : ComplexRationalPoint C σ} (γ : Path p q) :
    abelRealPrimitive C σ hSmooth p ω q = (abelPathIntegral C σ hSmooth γ ω).re :=
  realAbelPathIntegral_eq_of_zero_periods C σ hSmooth p ω hperiod _ γ

@[simp] theorem abelRealPrimitive_base (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0) :
    abelRealPrimitive C σ hSmooth p ω p = 0 := by
  rw [abelRealPrimitive_eq_of_path C σ hSmooth p ω hperiod (Path.refl p),
    abelPathIntegral_refl]
  rfl

/-- Literal endpoint increments of the constructed real primitive. -/
theorem abelRealPrimitive_add_increment (p : ComplexRationalPoint C σ)
    (ω : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth)
    (hperiod : ∀ γ : Path p p, (abelPathIntegral C σ hSmooth γ ω).re = 0)
    {q r : ComplexRationalPoint C σ} (δ : Path q r) :
    abelRealPrimitive C σ hSmooth p ω r =
      abelRealPrimitive C σ hSmooth p ω q + (abelPathIntegral C σ hSmooth δ ω).re := by
  letI := connectedComplexFibre_pathConnectedSpace C σ hSmooth
  let γ := PathConnectedSpace.somePath p q
  rw [abelRealPrimitive_eq_of_path C σ hSmooth p ω hperiod (γ.trans δ),
    abelRealPrimitive_eq_of_path C σ hSmooth p ω hperiod γ, abelPathIntegral_trans]
  rfl

end ArithCoh.Archimedean.ThetaFamily
