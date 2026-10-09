module

public import RequestProject.Archimedean.ComplexFibreSmoothWeakH1Map
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarSmoothRegularity

/-! The actual smooth Dolbeault cokernel is canonically the finite-dimensional
weak L² cokernel. Injectivity follows from proved smooth regularity of every
weak primitive of an original smooth form. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)
local instance smoothWeakH1EquivalencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
local instance smoothWeakH1EquivalenceAddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance smoothWeakH1EquivalenceHasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

theorem complexFibreOpenSmoothH1ToWeakH1_injective :
    Function.Injective (complexFibreOpenSmoothH1ToWeakH1 C σ hSmooth L P A H) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  induction q using Submodule.Quotient.induction_on with
  | _ α =>
    change Submodule.Quotient.mk
      (complexFibreSmoothFormToL2 C σ hSmooth L P H α) = 0 at hq
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq
    obtain ⟨s, hs⟩ := complexFibreIntegratedGlobalGraph_smooth_primitive C σ hSmooth L P A H g α hg
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, hs⟩

/-- The canonical comparison induced by the original smooth embedding. -/
def complexFibreOpenSmoothH1WeakEquiv :
    (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
      LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) ≃ₗ[ℂ]
        ComplexFibreIntegratedWeakL2H1 C σ hSmooth L P A H :=
  LinearEquiv.ofBijective (complexFibreOpenSmoothH1ToWeakH1 C σ hSmooth L P A H)
    ⟨complexFibreOpenSmoothH1ToWeakH1_injective C σ hSmooth L P A H,
      complexFibreOpenSmoothH1ToWeakH1_surjective C σ hSmooth L P A H⟩

include P A H in
/-- Finite-dimensionality of the actual full smooth Dolbeault cokernel,
proved from compactness and local elliptic regularity. -/
theorem complexFibreOpenSmoothH1_finiteDimensional :
    FiniteDimensional ℂ
      (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
        LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) := by
  letI := complexFibreIntegratedWeakL2H1_finiteDimensional C σ hSmooth L P A H
  exact FiniteDimensional.of_injective
    (complexFibreOpenSmoothH1ToWeakH1 C σ hSmooth L P A H)
    (complexFibreOpenSmoothH1ToWeakH1_injective C σ hSmooth L P A H)

end ArithCoh.Archimedean
