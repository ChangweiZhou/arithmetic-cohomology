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
local notation "X" => complexFibre C σ
local notation "f" => complexFibreMap C σ
local notation "Pt" => FamilySection f

/-- The original point restriction, factored through the exact suffix cokernel. -/
def actualRRSuffixPointQuotientMap (N : X.Modules) (ss : List Pt)
    (p : Pt) (hp : p ∈ ss) :
    cokernel (iteratedInclusion f N ss) ⟶ restrictQuot p.val N :=
  cokernel.desc (iteratedInclusion f N ss)
    ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N)
    ((orderedZero%) C σ N ss p hp)

@[reassoc] theorem actualRRSuffixPointQuotientMap_projection
    (N : X.Modules) (ss : List Pt) (p : Pt) (hp : p ∈ ss) :
    cokernel.π (iteratedInclusion f N ss) ≫
      actualRRSuffixPointQuotientMap C σ N ss p hp =
        (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app N :=
  cokernel.π_desc _ _ _

/-- The actual suffix evaluation on H0, using the original point H0 readback. -/
def actualRRSuffixPointEvaluation (N : X.Modules) (ss : List Pt)
    (p : Pt) (hp : p ∈ ss) :
    HR (baseHom f) (cokernel (iteratedInclusion f N ss)) 0 →ₗ[ℂ]
      GeometricComplexPointFibre N p.val :=
  (supportedH0PointFibre f p.val p.property N).toLinearMap.comp
    (cohomologyLinearMap (baseHom f)
      (actualRRSuffixPointQuotientMap C σ N ss p hp) 0)

/-- The literal inclusion on fibres, valid for an entire suffix inclusion. -/
def actualRRSuffixFibreInclusion (N : X.Modules) (ss : List Pt) (p : Pt) :
    GeometricComplexPointFibre (iteratedKernel f N ss) p.val →ₗ[ℂ]
      GeometricComplexPointFibre N p.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
    ((Scheme.Modules.pullback p.val).map (iteratedInclusion f N ss))).hom

section ActualFiltration
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (N : X.Modules) (hN : LocallyRankOne N) (p : Pt) (ss : List Pt)
local instance : IsProper f := complexFibreMap_isProper C σ
local instance : SmoothOfRelativeDimension 1 f :=
  complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
local notation "M" => iteratedKernel f N ss
local notation "S1" => insertionSequence p.val M
local notation "S2" => ShortComplex.cokernelSequence (iteratedInclusion f N ss)

private theorem actualRRSuffixFirst_shortExact : S1.ShortExact := by
  letI := closedImmersion_unit_epi p.val M (iteratedKernel_locallyRankOne f N hN ss)
  exact kernelSequence_shortExact _
private theorem actualRRSuffixSecond_shortExact : S2.ShortExact :=
  OriginalCokernel.cokernelSequence_shortExact _

/-- Exactly the supported filtration of the existing original suffix step. -/
def actualRRSuffixSupportedFiltration : ShortComplex X.Modules :=
  OriginalCokernel.supportedFiltration
    (actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss)
    (actualRRSuffixSecond_shortExact C σ N ss)
local notation "SQ" => actualRRSuffixSupportedFiltration C σ hSmooth N hN p ss

/-- The head component of the injection is the actual inclusion on the fibre. -/
theorem actualRRSuffixFiltration_first_head :
    SQ.f ≫ actualRRSuffixPointQuotientMap C σ N (p :: ss) p (List.mem_cons_self) =
      ((Scheme.Modules.pullback p.val) ⋙ Scheme.Modules.pushforward p.val).map
        (iteratedInclusion f N ss) := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  letI : Epi S1.g := h1.epi_g
  apply (cancel_epi S1.g).1
  rw [← Category.assoc, ← (OriginalCokernel.firstOriginalToTotal h1 h2).comm₂₃,
    Category.assoc, actualRRSuffixPointQuotientMap_projection]
  exact (Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.naturality
    (iteratedInclusion f N ss)

/-- Every later original support component of the head injection is zero. -/
theorem actualRRSuffixFiltration_first_tail (r : Pt) (hr : r ∈ ss) :
    SQ.f ≫ actualRRSuffixPointQuotientMap C σ N (p :: ss) r
      (List.mem_cons_of_mem p hr) = 0 := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  letI : Epi S1.g := h1.epi_g
  apply (cancel_epi S1.g).1
  rw [← Category.assoc, ← (OriginalCokernel.firstOriginalToTotal h1 h2).comm₂₃,
    Category.assoc, actualRRSuffixPointQuotientMap_projection, comp_zero]
  exact (orderedZero%) C σ N ss r hr

/-- The projection keeps precisely the same later original support components. -/
theorem actualRRSuffixFiltration_second_tail (r : Pt) (hr : r ∈ ss) :
    SQ.g ≫ actualRRSuffixPointQuotientMap C σ N ss r hr =
      actualRRSuffixPointQuotientMap C σ N (p :: ss) r
        (List.mem_cons_of_mem p hr) := by
  let h1 := actualRRSuffixFirst_shortExact C σ hSmooth N hN p ss
  let h2 := actualRRSuffixSecond_shortExact C σ N ss
  apply (cancel_epi (cokernel.π (iteratedInclusion f N (p :: ss)))).1
  rw [← Category.assoc,
    ← (OriginalCokernel.totalToSecondOriginal h1 h2).comm₂₃,
    Category.id_comp, actualRRSuffixPointQuotientMap_projection,
    actualRRSuffixPointQuotientMap_projection]

/-- H0 head readback, including the unchanged original H0-to-fibre normalization. -/
theorem actualRRSuffixFiltration_first_head_evaluation
    (x : HR (baseHom f) (restrictQuot p.val M) 0) :
    actualRRSuffixPointEvaluation C σ N (p :: ss) p (List.mem_cons_self)
        (cohomologyLinearMap (baseHom f) SQ.f 0 x) =
      actualRRSuffixFibreInclusion C σ N ss p
        (supportedH0PointFibre f p.val p.property M x) := by
  change supportedH0PointFibre f p.val p.property N
    (((cohomologyLinearMap (baseHom f) _ 0).comp
      (cohomologyLinearMap (baseHom f) SQ.f 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_first_head C σ hSmooth N hN p ss]
  exact H0AddEquiv_comp_mk₀ ⊤ x
    ((moduleSheafToAb X).map
      (((Scheme.Modules.pullback p.val) ⋙ Scheme.Modules.pushforward p.val).map
        (iteratedInclusion f N ss)))

/-- The same injection has no other support component. -/
theorem actualRRSuffixFiltration_first_tail_evaluation
    (r : Pt) (hr : r ∈ ss) (x : HR (baseHom f) (restrictQuot p.val M) 0) :
    actualRRSuffixPointEvaluation C σ N (p :: ss) r (List.mem_cons_of_mem p hr)
      (cohomologyLinearMap (baseHom f) SQ.f 0 x) = 0 := by
  change supportedH0PointFibre f r.val r.property N
    (((cohomologyLinearMap (baseHom f) _ 0).comp
      (cohomologyLinearMap (baseHom f) SQ.f 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_first_tail C σ hSmooth N hN p ss r hr]
  simp only [cohomologyLinearMap_apply, Functor.map_zero, H'map_zero, map_zero]

/-- H0 projection readback on the literal retained suffix, without reordering. -/
theorem actualRRSuffixFiltration_second_tail_evaluation
    (r : Pt) (hr : r ∈ ss)
    (x : HR (baseHom f) (cokernel (iteratedInclusion f N (p :: ss))) 0) :
    actualRRSuffixPointEvaluation C σ N ss r hr
      (cohomologyLinearMap (baseHom f) SQ.g 0 x) =
      actualRRSuffixPointEvaluation C σ N (p :: ss) r
        (List.mem_cons_of_mem p hr) x := by
  change supportedH0PointFibre f r.val r.property N
    (((cohomologyLinearMap (baseHom f) _ 0).comp
      (cohomologyLinearMap (baseHom f) SQ.g 0)) x) = _
  rw [← PointPair.moduleMap_comp,
    actualRRSuffixFiltration_second_tail C σ hSmooth N hN p ss r hr]
  rfl
end ActualFiltration
end ArithCoh.Faltings.RiemannRochConstruction
