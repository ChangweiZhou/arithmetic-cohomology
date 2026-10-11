import RequestProject.Archimedean.ComplexFibreIntegratedH0Metric

/-! Single-import endpoint audit of the actual integrated degree-zero metric.
No metric, isometry, norm-equality, finite-dimensionality, or regularity
hypothesis is added to the geometric data. -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean.IntegratedH0MetricAudit

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance pointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "H0" => ComplexFibreIntegratedH0 C σ hSmooth L P A H
local notation "Graph" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "Harm" => complexFibreIntegratedHarmonicKernel C σ hSmooth L P A H
local notation "e" => complexFibreIntegratedH0IsometryHarmonic C σ hSmooth L P A H
local notation "repr" => complexFibreIntegratedH0EquivSmoothKernel C σ hSmooth L P A H
local notation "Pairing" => complexFibreIntegratedLinePairing C σ hSmooth L P A H

local instance graphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph

local instance harmonicInnerProductSpace : InnerProductSpace ℂ Harm :=
  Submodule.innerProductSpace Harm

example : NormedAddCommGroup H0 := inferInstance
example : InnerProductSpace ℂ H0 := inferInstance

theorem actualH0FiniteDimensional : FiniteDimensional ℂ H0 :=
  complexFibreLineDolbeaultH0_finiteDimensional C σ hSmooth L P A H

local instance h0FiniteDimensional : FiniteDimensional ℂ H0 :=
  actualH0FiniteDimensional C σ hSmooth L P A H

/-- A finite Hermitian basis is constructed from the exported metric. -/
def actualH0OrthonormalBasis : OrthonormalBasis (Fin (Module.finrank ℂ H0)) ℂ H0 :=
  stdOrthonormalBasis ℂ H0

theorem actualComparison :
    (e).toLinearEquiv = complexFibreIntegratedH0LinearEquivHarmonic C σ hSmooth L P A H :=
  rfl

theorem actualNorm (u : H0) : ‖e u‖ = ‖u‖ := (e).norm_map u

theorem actualMetricInner (u v : H0) :
    ⟪u, v⟫_ℂ = Pairing ((repr) u).val ((repr) v).val :=
  complexFibreIntegratedH0_inner C σ hSmooth L P A H u v

theorem actualMetricNormSq (u : H0) :
    ‖u‖ ^ 2 = complexFibreIntegratedScalarEnergy C σ hSmooth L P A H ((repr) u).val :=
  complexFibreIntegratedH0_norm_sq C σ hSmooth L P A H u

theorem actualHarmonicInner (u v : H0) :
    ⟪e u, e v⟫_ℂ = Pairing ((repr) u).val ((repr) v).val :=
  complexFibreIntegratedH0IsometryHarmonic_inner C σ hSmooth L P A H u v

theorem actualInput (u : H0) :
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H (e u).val =
      complexFibreLineL2Embedding C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm ((repr) u).val) :=
  complexFibreIntegratedH0IsometryHarmonic_input C σ hSmooth L P A H u

#check @complexFibreIntegratedH0IsometryHarmonic
#check @complexFibreIntegratedH0IsometryResolventOne
#check @actualComparison
#check @actualH0FiniteDimensional
#check @actualH0OrthonormalBasis
#print axioms complexFibreIntegratedH0IsometryHarmonic
#print axioms complexFibreIntegratedH0IsometryResolventOne
#print axioms actualComparison
#print axioms actualNorm
#print axioms actualMetricInner
#print axioms actualMetricNormSq
#print axioms actualHarmonicInner
#print axioms actualInput
#print axioms actualH0FiniteDimensional
#print axioms actualH0OrthonormalBasis

end ArithCoh.Archimedean.IntegratedH0MetricAudit
