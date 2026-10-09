module

public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalFiniteKernel
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison

/-!
# Finite dimension of the original smooth holomorphic kernel

The literal smooth kernel injects into the proved finite kernel of the genuine
closed integrated operator. No weak regularity theorem is needed for this
injection, and no surjectivity onto the weak kernel is claimed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteHolomorphicH0PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreSmoothToIntegratedGraph :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      complexFibreIntegratedGlobalGraph C σ hSmooth L P A H :=
  ((complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H).codRestrict _
    (fun f => (complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth L P A H f).property)).comp
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm.toLinearMap

def complexFibreSmoothKernelToIntegratedKernel :
    LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤) →ₗ[ℂ]
      LinearMap.ker (complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H).toLinearMap :=
  ((complexFibreSmoothToIntegratedGraph C σ hSmooth L P A H).comp
    (LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤)).subtype).codRestrict _ (by
      intro f
      change complexFibreSmoothFormToL2 C σ hSmooth L P H
        (complexFibreOpenLineDbar C σ hSmooth L ⊤ f.val) = 0
      rw [show complexFibreOpenLineDbar C σ hSmooth L ⊤ f.val = 0 from f.property, map_zero])

theorem complexFibreSmoothKernelToIntegratedKernel_injective :
    Function.Injective (complexFibreSmoothKernelToIntegratedKernel C σ hSmooth L P A H) := by
  intro f g hfg
  have he := congrArg (fun q =>
    complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H q.val) hfg
  change complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm f.val) =
    complexFibreLineL2Embedding C σ hSmooth L P A H
      ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm g.val) at he
  exact Subtype.ext ((complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).symm.injective
    ((complexFibreLineL2Embedding C σ hSmooth L P A H).injective he))

include P A H in
theorem complexFibreOpenLineDbar_kernel_finiteDimensional :
    FiniteDimensional ℂ (LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤)) := by
  letI := complexFibreIntegratedGlobalGraphDerivative_finiteDimensional_ker C σ hSmooth L P A H
  exact FiniteDimensional.of_injective
    (complexFibreSmoothKernelToIntegratedKernel C σ hSmooth L P A H)
    (complexFibreSmoothKernelToIntegratedKernel_injective C σ hSmooth L P A H)

def complexFibreGlobalKernelToOpenKernel :
    LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L) →ₗ[ℂ]
      LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤) :=
  ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm.toLinearMap.comp
    (LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)).subtype).codRestrict _ (by
      intro f
      apply (complexFibreOpenLineOneTopEquiv C σ hSmooth L).injective
      have he := congrArg (fun T => T
        ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm f.val))
          (complexFibreOpenLineDbar_top C σ hSmooth L)
      change (complexFibreOpenLineOneTopEquiv C σ hSmooth L)
        (complexFibreOpenLineDbar C σ hSmooth L ⊤
          ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm f.val)) =
        complexFibreGlobalLineDbar C σ hSmooth L
          ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L)
            ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm f.val)) at he
      rw [LinearEquiv.apply_symm_apply] at he
      have hz : (complexFibreOpenLineOneTopEquiv C σ hSmooth L)
          (0 : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) =
          (0 : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :=
        map_zero (complexFibreOpenLineOneTopEquiv C σ hSmooth L).toLinearMap
      exact he.trans (f.property.trans hz.symm))

theorem complexFibreGlobalKernelToOpenKernel_injective :
    Function.Injective (complexFibreGlobalKernelToOpenKernel C σ hSmooth L) := by
  intro f g hfg
  exact Subtype.ext ((complexFibreOpenLineZeroTopEquiv C σ hSmooth L).symm.injective
    (congrArg Subtype.val hfg))

include P A H in
theorem complexFibreGlobalLineDbar_kernel_finiteDimensional :
    FiniteDimensional ℂ (LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)) := by
  letI := complexFibreOpenLineDbar_kernel_finiteDimensional C σ hSmooth L P A H
  exact FiniteDimensional.of_injective
    (K := ℂ) (V₂ := LinearMap.ker (complexFibreOpenLineDbar C σ hSmooth L ⊤))
    (complexFibreGlobalKernelToOpenKernel C σ hSmooth L)
    (complexFibreGlobalKernelToOpenKernel_injective C σ hSmooth L)

include P A H in
/-- The independently defined degree-zero Dolbeault cohomology is finite dimensional. -/
theorem complexFibreLineDolbeaultH0_finiteDimensional :
    FiniteDimensional ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0) := by
  letI := complexFibreGlobalLineDbar_kernel_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreLineDolbeaultH0IsoKernel C σ hSmooth L).toLinearEquiv.symm.finiteDimensional

include P A H in
/-- The actual intrinsic holomorphic sheaf H0 has finite complex dimension. -/
theorem complexFibreHolomorphicLineSheafH0_finiteDimensional :
    FiniteDimensional ℂ ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤) := by
  letI := complexFibreLineDolbeaultH0_finiteDimensional C σ hSmooth L P A H
  exact (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).finiteDimensional

end ArithCoh.Archimedean
