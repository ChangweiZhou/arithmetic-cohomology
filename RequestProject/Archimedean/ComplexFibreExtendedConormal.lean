import RequestProject.Archimedean.ComplexFibreConormalChartComparison
import RequestProject.Archimedean.ComplexFibreConormalPolynomial

/-! The original arithmetic conormal on an actual refined complex chart.
The target is the scalar extension of the independently defined coordinate
polynomial conormal. Every comparison is the previously constructed actual
map; no conormal presentation or comparison is supplied as a premise. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ComplexFibreExtendedConormal

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

abbrev chartRing : CommRingCat :=
  Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i)

local instance chartAlgebra_ComplexFibreExtendedConormal : Algebra ℂ (chartRing C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

abbrev polynomialConormalModule : ModuleCat (chartRing C σ i) :=
  ModuleCat.of (chartRing C σ i) (complexFibreCoordinatePolynomialExtension C σ i).Cotangent

/-- The fixed actual comparison before further localization. -/
def standardConormalIso :
    (complexLine C σ (immersionConormalSheaf C.embedding)).restrict
        (complexFibreCurveChart_isAffineOpen C σ i).fromSpec ≅
      tilde (polynomialConormalModule C σ i) :=
  ComplexFibreConormalChartComparison.complexConormalChartIso C σ i ≪≫
    complexFibreOriginalConormalPolynomialIso C σ i

variable {T : CommRingCat} (f : chartRing C σ i ⟶ T)

/-- The actual refinement map, retaining its affine section map. -/
abbrev refinedChartMap : Spec T ⟶ complexFibre C σ :=
  Spec.map f ≫ (complexFibreCurveChart_isAffineOpen C σ i).fromSpec

abbrev extendedConormalModule : ModuleCat T :=
  (ModuleCat.extendScalars f.hom).obj (polynomialConormalModule C σ i)

/-- Canonical conormal presentation on every actual affine open refinement.
Principal localizations are the intended specialization; their point and
original-cover factorization are constructed in PrincipalConormalRefinement. -/
def refinedConormalIso [IsOpenImmersion (Spec.map f)] :
    (complexLine C σ (immersionConormalSheaf C.embedding)).restrict
        (refinedChartMap C σ i f) ≅
      tilde (extendedConormalModule C σ i f) :=
  (Scheme.Modules.restrictFunctorComp (Spec.map f)
      (complexFibreCurveChart_isAffineOpen C σ i).fromSpec).app
        (complexLine C σ (immersionConormalSheaf C.embedding)) ≪≫
    (Scheme.Modules.restrictFunctor (Spec.map f)).mapIso (standardConormalIso C σ i) ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map f)).app
      (tilde (polynomialConormalModule C σ i)) ≪≫
    (affineTildePullbackIso f).app (polynomialConormalModule C σ i)

end ArithCoh.Archimedean.ComplexFibreExtendedConormal
