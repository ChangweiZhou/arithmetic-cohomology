import RequestProject.Archimedean.ThetaFamily.OrderedHeadInsertionPullbackSequence

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Named literal carriers for the ordered five-term application

The original scalar, pulled tail, point kernel, and supported quotient are
named once so that the later HR finite-dimensional binders use those exact
objects. These are literal definitions, not alternative carriers or supplied
isomorphisms. Both rows retain their original insertion and quotient arrows.
Their comparison is the checked ordered insertion row, eta-aligned before
any cohomology instance is introduced. No HR input occurs in this owner.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
  (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
  (E : (complexFibre C σ).Modules)

/-- The literal complex scalar map of the actual complex fibre. -/
def orderedHeadFibreScalar : ℂ →+* Γ(complexFibre C σ, ⊤) :=
  (affineSectionScalarMap (complexFibreMap C σ) ⊤).hom

/-- The original remaining iterated-kernel tail, pulled to the actual fibre. -/
def orderedHeadPulledTail : (complexFibre C σ).Modules :=
  (Scheme.Modules.pullback (orderedFibreMap C σ (r + 1) b hb)).obj
    (iteratedKernel (orderedProjection C σ (r + 1))
      (orderedCoefficient C σ (r + 1) E) (orderedSections C σ (r + 1)).tail)

/-- The literal point insertion kernel of that same named pulled tail. -/
def orderedHeadPointKernel : (complexFibre C σ).Modules :=
  twistDown (orderedFibrePoint C σ (r + 1) b hb 0).val
    (orderedHeadPulledTail C σ r b hb E)

/-- The original supported quotient of that same named pulled tail. -/
def orderedHeadPointQuotient : (complexFibre C σ).Modules :=
  restrictQuot (orderedFibrePoint C σ (r + 1) b hb 0).val
    (orderedHeadPulledTail C σ r b hb E)

/-- The original pulled insertion row, with its middle stored as the same
named coefficient used by the target row and the later finite HR binders. -/
def orderedHeadPulledInsertionRow : ShortComplex (complexFibre C σ).Modules := by
  let M := iteratedKernel (orderedProjection C σ (r + 1))
    (orderedCoefficient C σ (r + 1) E) (orderedSections C σ (r + 1)).tail
  let s := graphOver (complexFibreMap C σ)
    (orderedParameterPoint C σ (r + 1) 0) (orderedParameterPoint_over C σ (r + 1) 0)
  let S := (insertionSequence s M).map
    (Scheme.Modules.pullback (orderedFibreMap C σ (r + 1) b hb))
  exact ShortComplex.mk (X₂ := orderedHeadPulledTail C σ r b hb E) S.f S.g S.zero

/-- The original point row stores all three named original objects literally. -/
def orderedHeadPointInsertionRow : ShortComplex (complexFibre C σ).Modules :=
  ShortComplex.mk
    (X₁ := orderedHeadPointKernel C σ r b hb E)
    (X₂ := orderedHeadPulledTail C σ r b hb E)
    (X₃ := orderedHeadPointQuotient C σ r b hb E)
    (insertionSequence (orderedFibrePoint C σ (r + 1) b hb 0).val
      (orderedHeadPulledTail C σ r b hb E)).f
    (insertionSequence (orderedFibrePoint C σ (r + 1) b hb 0).val
      (orderedHeadPulledTail C σ r b hb E)).g
    (insertionSequence (orderedFibrePoint C σ (r + 1) b hb 0).val
      (orderedHeadPulledTail C σ r b hb E)).zero

/-- The actual checked row comparison on these stored original objects.
Only ShortComplex eta is used to align its two literal rows. -/
def orderedHeadStoredInsertionRowIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hE : LocallyRankOne E) :
    orderedHeadPulledInsertionRow C σ r b hb E ≅
      orderedHeadPointInsertionRow C σ r b hb E := by
  exact orderedHeadInsertionPullbackShortComplexIso C σ r b hb hSmooth E hE

/-- The unchanged middle is the same named original pulled tail. -/
theorem orderedHeadStoredInsertionRowIso_middle
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hE : LocallyRankOne E) :
    (orderedHeadStoredInsertionRowIso C σ r b hb E hSmooth hE).hom.τ₂ =
      𝟙 (orderedHeadPulledTail C σ r b hb E) := by
  exact orderedHeadInsertionPullbackShortComplexIso_middle C σ r b hb hSmooth E hE

/-- Exactness of the original target row follows from the original closed
immersion unit and the constructed rank-one pulled tail. -/
theorem orderedHeadPointInsertionRow_shortExact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hE : LocallyRankOne E) :
    (orderedHeadPointInsertionRow C σ r b hb E).ShortExact := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ (r + 1)) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  let q := (orderedFibrePoint C σ (r + 1) b hb 0).val
  letI : IsClosedImmersion q :=
    familySection_closed (complexFibreMap C σ) (orderedFibrePoint C σ (r + 1) b hb 0)
  have hM : LocallyRankOne (iteratedKernel (orderedProjection C σ (r + 1))
      (orderedCoefficient C σ (r + 1) E) (orderedSections C σ (r + 1)).tail) :=
    iteratedKernel_locallyRankOne (orderedProjection C σ (r + 1))
      (orderedCoefficient C σ (r + 1) E) (pullback_locallyRankOne _ E hE)
      (orderedSections C σ (r + 1)).tail
  have hN : LocallyRankOne (orderedHeadPulledTail C σ r b hb E) :=
    pullback_locallyRankOne (orderedFibreMap C σ (r + 1) b hb) _ hM
  change (insertionSequence q (orderedHeadPulledTail C σ r b hb E)).ShortExact
  letI : Epi (insertionSequence q (orderedHeadPulledTail C σ r b hb E)).g :=
    closedImmersion_unit_epi q (orderedHeadPulledTail C σ r b hb E) hN
  exact { exact := ShortComplex.kernelSequence_exact ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app (orderedHeadPulledTail C σ r b hb E)) }

end ArithCoh.Archimedean.ThetaFamily
