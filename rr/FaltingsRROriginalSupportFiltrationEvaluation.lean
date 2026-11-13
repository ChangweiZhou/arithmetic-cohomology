import RequestProject.Faltings.OriginalPrimeOrderedQuotientSquare
import FaltingsRRActualRestrictionPointEvaluationEquiv

/-! SOURCE-ONLY. Component readback of the SAME original cokernel filtration
used in primeHorizontalSuffixImageNormStep. A suffix component is the unique
cokernel descent of its ORIGINAL point restriction. The two filtration arrows
are not replaced; their original projection-normalized squares determine every
component below. No splitting, quotient basis or metric is supplied. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration ArithCoh.Archimedean
open ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical
local macro "orderedZero%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernel
    `ArithCoh.Faltings.RiemannRochConstruction.primeOrderedInclusion_restriction_zero)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
attribute [local instance] primeNormHasExt primeNormPointHasExt primeNormPointInjectives

/-- The original point restriction, factored through the exact suffix cokernel. -/
def actualRRSuffixPointQuotientMap (N : (complexFibre C σ).Modules) (ss : List (FamilySection (complexFibreMap C σ)))
    (p : (FamilySection (complexFibreMap C σ))) (hp : p ∈ ss) :
    cokernel (iteratedInclusion (complexFibreMap C σ) N ss) ⟶ restrictQuot p.val N :=
  cokernel.desc (iteratedInclusion (complexFibreMap C σ) N ss)
    ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N)
    ((orderedZero%) C σ N ss p hp)

@[reassoc] theorem actualRRSuffixPointQuotientMap_projection
    (N : (complexFibre C σ).Modules) (ss : List (FamilySection (complexFibreMap C σ))) (p : (FamilySection (complexFibreMap C σ))) (hp : p ∈ ss) :
    cokernel.π (iteratedInclusion (complexFibreMap C σ) N ss) ≫
      actualRRSuffixPointQuotientMap C σ N ss p hp =
        (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N :=
  cokernel.π_desc _ _ _

/-- The actual suffix evaluation on H0, using the original point H0 readback. -/
def actualRRSuffixPointEvaluation (N : (complexFibre C σ).Modules) (ss : List (FamilySection (complexFibreMap C σ)))
    (p : (FamilySection (complexFibreMap C σ))) (hp : p ∈ ss) :
    HR (baseHom (complexFibreMap C σ)) (cokernel (iteratedInclusion (complexFibreMap C σ) N ss)) 0 →ₗ[ℂ]
      GeometricComplexPointFibre N p.val :=
  (supportedH0PointFibre (complexFibreMap C σ) p.val p.property N).toLinearMap.comp
    (cohomologyLinearMap (baseHom (complexFibreMap C σ))
      (actualRRSuffixPointQuotientMap C σ N ss p hp) 0)

/-- The literal inclusion on fibres, valid for an entire suffix inclusion. -/
def actualRRSuffixFibreInclusion (N : (complexFibre C σ).Modules) (ss : List (FamilySection (complexFibreMap C σ))) (p : (FamilySection (complexFibreMap C σ))) :
    GeometricComplexPointFibre (iteratedKernel (complexFibreMap C σ) N ss) p.val →ₗ[ℂ]
      GeometricComplexPointFibre N p.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullback p.val).map (iteratedInclusion (complexFibreMap C σ) N ss))).hom

section ActualFiltration
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (N : (complexFibre C σ).Modules) (hN : LocallyRankOne N) (p : (FamilySection (complexFibreMap C σ))) (ss : List (FamilySection (complexFibreMap C σ)))
local instance : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ

include hSmooth hN in
private theorem actualRRSuffixFirst_shortExact : (insertionSequence p.val (iteratedKernel (complexFibreMap C σ) N ss)).ShortExact := by
  letI := complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI := closedImmersion_unit_epi p.val (iteratedKernel (complexFibreMap C σ) N ss) (iteratedKernel_locallyRankOne (complexFibreMap C σ) N hN ss)
  exact kernelSequence_shortExact _
private theorem actualRRSuffixSecond_shortExact : (ShortComplex.cokernelSequence (iteratedInclusion (complexFibreMap C σ) N ss)).ShortExact :=
  OriginalCokernel.cokernelSequence_shortExact _

/-- Exactly the supported filtration of the existing original suffix step. -/
def actualRRSuffixSupportedFiltration : ShortComplex (complexFibre C σ).Modules :=
  OriginalCokernel.supportedFiltration
    (actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss)
    (actualRRSuffixSecond_shortExact C σ N ss)

/-- The head component of the injection is the actual inclusion on the fibre. -/
theorem actualRRSuffixFiltration_first_head :
    (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f ≫ actualRRSuffixPointQuotientMap C σ N (p :: ss) p (List.mem_cons_self) =
      ((Scheme.Modules.pullback p.val) ⋙ Scheme.Modules.pushforward p.val).map
        (iteratedInclusion (complexFibreMap C σ) N ss) := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  letI : Epi (insertionSequence p.val (iteratedKernel (complexFibreMap C σ) N ss)).g := h1.epi_g
  apply (cancel_epi (insertionSequence p.val (iteratedKernel (complexFibreMap C σ) N ss)).g).1
  rw [← Category.assoc]
  erw [← (OriginalCokernel.firstOriginalToTotal h1 h2).comm₂₃]
  rw [Category.assoc, ShortComplex.cokernelSequence_g,
    show cokernel.π (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
          (iteratedKernel (complexFibreMap C σ) N ss)) ≫
        iteratedInclusion (complexFibreMap C σ) N ss) ≫
        actualRRSuffixPointQuotientMap C σ N (p :: ss) p List.mem_cons_self =
      (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N from
      actualRRSuffixPointQuotientMap_projection C σ N (p :: ss) p List.mem_cons_self]
  exact (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.naturality
    (iteratedInclusion (complexFibreMap C σ) N ss)

/-- Every later original support component of the head injection is zero. -/
theorem actualRRSuffixFiltration_first_tail (r : (FamilySection (complexFibreMap C σ))) (hr : r ∈ ss) :
    (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f ≫ actualRRSuffixPointQuotientMap C σ N (p :: ss) r
      (List.mem_cons_of_mem p hr) = 0 := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  letI : Epi (insertionSequence p.val (iteratedKernel (complexFibreMap C σ) N ss)).g := h1.epi_g
  apply (cancel_epi (insertionSequence p.val (iteratedKernel (complexFibreMap C σ) N ss)).g).1
  rw [← Category.assoc]
  erw [← (OriginalCokernel.firstOriginalToTotal h1 h2).comm₂₃]
  rw [Category.assoc, ShortComplex.cokernelSequence_g,
    show cokernel.π (kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
          (iteratedKernel (complexFibreMap C σ) N ss)) ≫
        iteratedInclusion (complexFibreMap C σ) N ss) ≫
        actualRRSuffixPointQuotientMap C σ N (p :: ss) r (List.mem_cons_of_mem p hr) =
      (Scheme.Modules.pullbackPushforwardAdjunction r.val).unit.app N from
      actualRRSuffixPointQuotientMap_projection C σ N (p :: ss) r (List.mem_cons_of_mem p hr),
    comp_zero]
  exact (orderedZero%) C σ N ss r hr

/-- The projection keeps precisely the same later original support components. -/
theorem actualRRSuffixFiltration_second_tail (r : (FamilySection (complexFibreMap C σ))) (hr : r ∈ ss) :
    (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).g ≫ actualRRSuffixPointQuotientMap C σ N ss r hr =
      actualRRSuffixPointQuotientMap C σ N (p :: ss) r
        (List.mem_cons_of_mem p hr) := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  apply (cancel_epi (cokernel.π (iteratedInclusion (complexFibreMap C σ) N (p :: ss)))).1
  rw [← Category.assoc]
  erw [← (OriginalCokernel.totalToSecondOriginal h1 h2).comm₂₃]
  simp only [OriginalCokernel.totalToSecondOriginal, Category.id_comp, Category.assoc]
  erw [actualRRSuffixPointQuotientMap_projection, actualRRSuffixPointQuotientMap_projection]

/-- H0 head readback, including the unchanged original H0-to-fibre normalization. -/
theorem actualRRSuffixFiltration_first_head_evaluation
    (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot p.val (iteratedKernel (complexFibreMap C σ) N ss)) 0) :
    actualRRSuffixPointEvaluation C σ N (p :: ss) p (List.mem_cons_self)
        (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f 0 x) =
      actualRRSuffixFibreInclusion C σ N ss p
        (supportedH0PointFibre (complexFibreMap C σ) p.val p.property (iteratedKernel (complexFibreMap C σ) N ss) x) := by
  change supportedH0PointFibre (complexFibreMap C σ) p.val p.property N
    (((cohomologyLinearMap (baseHom (complexFibreMap C σ)) _ 0).comp
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_first_head C σ hSmooth N hN p ss]
  exact H0AddEquiv_comp_mk₀ ⊤ x
    ((moduleSheafToAb (complexFibre C σ)).map
      (((Scheme.Modules.pullback p.val) ⋙ Scheme.Modules.pushforward p.val).map
        (iteratedInclusion (complexFibreMap C σ) N ss)))

/-- The same injection has no other support component. -/
theorem actualRRSuffixFiltration_first_tail_evaluation
    (r : (FamilySection (complexFibreMap C σ))) (hr : r ∈ ss) (x : HR (baseHom (complexFibreMap C σ)) (restrictQuot p.val (iteratedKernel (complexFibreMap C σ) N ss)) 0) :
    actualRRSuffixPointEvaluation C σ N (p :: ss) r (List.mem_cons_of_mem p hr)
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f 0 x) = 0 := by
  change supportedH0PointFibre (complexFibreMap C σ) r.val r.property N
    (((cohomologyLinearMap (baseHom (complexFibreMap C σ)) _ 0).comp
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).f 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_first_tail C σ hSmooth N hN p ss r hr]
  simp only [cohomologyLinearMap_apply, Functor.map_zero, H'map_zero, map_zero]

/-- H0 projection readback on the literal retained suffix, without reordering. -/
theorem actualRRSuffixFiltration_second_tail_evaluation
    (r : (FamilySection (complexFibreMap C σ))) (hr : r ∈ ss)
    (x : HR (baseHom (complexFibreMap C σ)) (cokernel (iteratedInclusion (complexFibreMap C σ) N (p :: ss))) 0) :
    actualRRSuffixPointEvaluation C σ N ss r hr
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).g 0 x) =
      actualRRSuffixPointEvaluation C σ N (p :: ss) r
        (List.mem_cons_of_mem p hr) x := by
  change supportedH0PointFibre (complexFibreMap C σ) r.val r.property N
    (((cohomologyLinearMap (baseHom (complexFibreMap C σ)) _ 0).comp
      (cohomologyLinearMap (baseHom (complexFibreMap C σ)) (actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss).g 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_second_tail C σ hSmooth N hN p ss r hr]
  rfl
end ActualFiltration
end ArithCoh.Faltings.RiemannRochConstruction
