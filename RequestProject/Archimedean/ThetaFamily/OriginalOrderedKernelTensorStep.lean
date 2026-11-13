import RequestProject.Archimedean.ThetaFamily.OriginalIdealTensorKernelIso
import RequestProject.Archimedean.ThetaFamily.OrderedRigidifiedFamily

/-!
# One actual ordered graph-kernel step as ideal tensor

The ideal and coefficient frames are obtained from the smooth actual ordered
family. The forward map is the proved original ideal multiplication lift, and
its composite to the original coefficient is normalized by the original
iterated inclusion. Repeated and colliding sections are allowed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]

/-- The actual first ordered graph ideal tensors the actual remaining kernel
to the original ordered line family. The same map preserves the full original
insertion into the pulled-back coefficient. No distinctness or cohomology
hypothesis is used. -/
theorem orderedLineFamily_headIdealTensor
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    let π := orderedProjection C σ (r + 1)
    let A := orderedCoefficient C σ (r + 1) E
    let ss := (orderedSections C σ (r + 1)).tail
    let s := graphOver (complexFibreMap C σ)
      (orderedParameterPoint C σ (r + 1) 0)
      (orderedParameterPoint_over C σ (r + 1) 0)
    let M := iteratedKernel π A ss
    ∃ e : sheafTensor s.ker.toModules M ≅ orderedLineFamily C σ (r + 1) E,
      e.hom ≫ iteratedInclusion π A (orderedSections C σ (r + 1)) =
        (sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom) ≫
          iteratedInclusion π A ss := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ (r + 1)) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  let π := orderedProjection C σ (r + 1)
  let A := orderedCoefficient C σ (r + 1) E
  let ss := (orderedSections C σ (r + 1)).tail
  let s := graphOver (complexFibreMap C σ)
    (orderedParameterPoint C σ (r + 1) 0)
    (orderedParameterPoint_over C σ (r + 1) 0)
  have hs : s ≫ π = 𝟙 (orderedParameters C σ (r + 1)).left :=
    graphOver_snd _ _ _
  let t : FamilySection π := ⟨s, hs⟩
  letI : IsClosedImmersion s := familySection_closed π t
  have hsections : orderedSections C σ (r + 1) = t :: ss := by
    simp only [orderedSections, List.ofFn_succ, List.tail_cons, ss]
    rfl
  let M := iteratedKernel π A ss
  have hM : LocallyRankOne M :=
    iteratedKernel_locallyRankOne π A (pullback_locallyRankOne _ E hE) ss
  have hI : LocallyRankOne s.ker.toModules :=
    invertibleIdeal_toModules_locallyRankOne s.ker
      (smoothCurveSection_idealIsInvertible π s hs)
  letI : IsIso (originalIdealTensorKernelMap s M) :=
    originalIdealTensorKernelMap_isIso s M hI hM
  change ∃ e : sheafTensor s.ker.toModules M ≅ iteratedKernel π A
      (orderedSections C σ (r + 1)),
    e.hom ≫ iteratedInclusion π A (orderedSections C σ (r + 1)) =
      (sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom) ≫
        iteratedInclusion π A ss
  rw [hsections]
  change ∃ e : sheafTensor s.ker.toModules M ≅ twistDown s M,
    e.hom ≫ ((insertionSequence s M).f ≫ iteratedInclusion π A ss) =
      (sheafTensorMap s.ker.toModulesι (𝟙 M) ≫ (sheafTensorLeftUnitIso M).hom) ≫
        iteratedInclusion π A ss
  refine ⟨asIso (originalIdealTensorKernelMap s M), ?_⟩
  change originalIdealTensorKernelMap s M ≫
      ((insertionSequence s M).f ≫ iteratedInclusion π A ss) = _
  rw [← Category.assoc, originalIdealTensorKernelMap_inclusion]

end ArithCoh.Archimedean.ThetaFamily
