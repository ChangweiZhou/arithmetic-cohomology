import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricTopologicalDescent

/-!
# Universal continuous descent of an original invariant scheme morphism

For any scheme Y (not necessarily affine), source iteration 76 proves that
the genuine global quotient q:B→Q has exactly swap-orbit point fibres.
An invariant scheme map f:B→Y is therefore constant on those fibres.
Iteration 73's quotient-topology lemma then constructs a unique
continuous factor Q→Y. This does NOT establish a scheme morphism:
the invariant structure-sheaf gluing remains open.

Uncompiled source candidate (U); no Lean/Lake/CI/kernel run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

theorem complexFibreOriginalGlobalSymmetric_invariant_fibreConstant
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
    (x y : complexFibreOriginalOrderedPairBase C σ)
    (h : complexFibreOriginalGlobalSymmetricQuotient C σ x =
      complexFibreOriginalGlobalSymmetricQuotient C σ y) :
    f x = f y := by
  rcases complexFibreOriginalGlobalSymmetricQuotient_fibreOrbit
    C σ x y h with hxy | hxy
  · exact congrArg f hxy
  · have hfy := congrArg
      (fun g : complexFibreOriginalOrderedPairBase C σ ⟶ Y => g y) hf
    have hy : f (complexFibreOriginalOrderedPairSwap C σ y) = f y := by
      simpa only [Scheme.Hom.comp_apply] using hfy
    simpa only [hxy] using hy

theorem complexFibreOriginalGlobalSymmetric_invariant_continuous_existsUnique
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f) :
    ∃! g : complexFibreOriginalSymmetricGluedScheme C σ → Y,
      Continuous g ∧
      ∀ x : complexFibreOriginalOrderedPairBase C σ,
        g (complexFibreOriginalGlobalSymmetricQuotient C σ x) = f x := by
  exact complexFibreOriginalGlobalSymmetricQuotient_continuous_existsUnique
    C σ hSmooth f f.continuous
    (complexFibreOriginalGlobalSymmetric_invariant_fibreConstant C σ f hf)

end ArithCoh.Archimedean
