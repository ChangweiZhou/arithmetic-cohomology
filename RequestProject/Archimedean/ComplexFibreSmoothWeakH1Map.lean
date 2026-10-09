module

public import RequestProject.Archimedean.ComplexFibreWeakH1SmoothRepresentatives

/-!
# The actual smooth-to-weak degree-one comparison

The genuine integrated embedding induces a complex-linear map from the full
smooth cokernel to the weak L² cokernel. It is surjective by the proved finite
weak dimension and density. Injectivity is deliberately left to the local
regularity theorem: no weak primitive is assumed smooth here.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance smoothWeakH1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The class of the literal smooth derivative vanishes in the genuine weak quotient. -/
theorem complexFibreSmoothFormToWeakH1_dbar
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreSmoothFormToWeakH1 C σ hSmooth L P A H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f) = 0 := by
  change Submodule.Quotient.mk
    (complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ f)) = (0 :
        ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H
    ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f), ?_⟩
  change complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
    (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f)) = _
  rw [complexFibreIntegratedGlobalGraphOfSmooth_derivative]
  change complexFibreSmoothFormToL2 C σ hSmooth L P H
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
        ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f))) = _
  rw [LinearEquiv.apply_symm_apply]

local instance smoothWeakH1AddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance smoothWeakH1HasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

/-- The actual full smooth cokernel maps to the weak L² cokernel. -/
def complexFibreOpenSmoothH1ToWeakH1 :
    (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
      LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) →ₗ[ℂ]
        ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H :=
  (LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)).liftQ
    (complexFibreSmoothFormToWeakH1 C σ hSmooth L P A H) (by
      rintro _ ⟨f, rfl⟩
      exact complexFibreSmoothFormToWeakH1_dbar C σ hSmooth L P A H f)

/-- Every actual weak class is the class of a smooth form. -/
theorem complexFibreOpenSmoothH1ToWeakH1_surjective :
    Function.Surjective (complexFibreOpenSmoothH1ToWeakH1 C σ hSmooth L P A H) := by
  intro q
  obtain ⟨s, hs⟩ := complexFibreSmoothFormToWeakH1_surjective C σ hSmooth L P A H q
  exact ⟨Submodule.Quotient.mk s, hs⟩

end ArithCoh.Archimedean
