import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric

/-! Single-import audit of the original Dolbeault and intrinsic sheaf H1
metrics. The only inputs are the curve, embedding, smoothness, line module,
partition, area density, coefficient metric, and local rank-one condition.
No metric-comparison, finite-dimensionality, or regularity premise is added. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean.IntegratedH1MetricAudit

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance pointTopology_ComplexFibreIntegratedH1MetricAudit : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "eW" => complexFibreIntegratedH1IsometryWeak C σ hSmooth L P A H
local notation "eH" => complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H

example : NormedAddCommGroup H1 := inferInstance
example : InnerProductSpace ℂ H1 := inferInstance

theorem actualH1FiniteDimensional : FiniteDimensional ℂ H1 := inferInstance

def actualH1OrthonormalBasis : OrthonormalBasis (Fin (Module.finrank ℂ H1)) ℂ H1 :=
  stdOrthonormalBasis ℂ H1

theorem actualWeakComparison :
    (eW).toLinearEquiv = complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H :=
  complexFibreIntegratedH1IsometryWeak_toLinearEquiv C σ hSmooth L P A H

theorem actualHarmonicComparison :
    (eH).toLinearEquiv =
      (complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H).trans
        (complexFibreIntegratedWeakL2H1EquivHarmonicOne C σ hSmooth L P A H) := rfl

/-- The norm on the right is the literal standard quotient norm of actual L2 forms. -/
theorem actualWeakQuotientNorm (u : H1) :
    ‖u‖ = ‖(complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H u :
      ComplexFibreFormL2 C σ hSmooth L P H ⧸
        LinearMap.range (complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth L P A H).toLinearMap)‖ :=
  complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H u

theorem actualHarmonicNorm (u : H1) : ‖eH u‖ = ‖u‖ := (eH).norm_map u

variable (hL : LocallyRankOne L)

local notation "SheafH1" => ComplexFibreIntegratedSheafH1 C σ hSmooth L P A H hL
local notation "eS" => complexFibreIntegratedH1IsometrySheafH1 C σ hSmooth L P A H hL

example : NormedAddCommGroup SheafH1 := inferInstance
example : InnerProductSpace ℂ SheafH1 := inferInstance

theorem actualSheafH1FiniteDimensional : FiniteDimensional ℂ SheafH1 := inferInstance

theorem actualSheafComparison :
    (eS).toLinearEquiv =
      complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL := rfl

theorem actualSheafHarmonicComparison :
    (complexFibreIntegratedSheafH1IsometryHarmonic C σ hSmooth L P A H hL).toLinearEquiv =
      complexFibreHolomorphicSheafH1HarmonicEquiv C σ hSmooth L P A H hL :=
  complexFibreIntegratedSheafH1IsometryHarmonic_toLinearEquiv C σ hSmooth L P A H hL

theorem actualSheafWeakQuotientNorm (u : SheafH1) :
    ‖u‖ = ‖complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H
      ((complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).symm u)‖ :=
  complexFibreIntegratedSheafH1_norm_eq_weak C σ hSmooth L P A H hL u

#check @actualWeakComparison
#check @actualHarmonicComparison
#check @actualWeakQuotientNorm
#check @actualSheafComparison
#check @actualSheafHarmonicComparison
#check @actualSheafWeakQuotientNorm
#check @actualH1FiniteDimensional
#check @actualSheafH1FiniteDimensional
#print axioms actualH1OrthonormalBasis
#print axioms actualWeakQuotientNorm
#print axioms actualHarmonicNorm
#print axioms actualSheafHarmonicComparison
#print axioms actualSheafWeakQuotientNorm
#print axioms actualSheafH1FiniteDimensional

end ArithCoh.Archimedean.IntegratedH1MetricAudit
