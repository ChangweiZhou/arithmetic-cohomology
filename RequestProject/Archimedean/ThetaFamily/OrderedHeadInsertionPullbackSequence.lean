import RequestProject.Archimedean.ThetaFamily.OriginalInsertionPullbackSequence
import RequestProject.Archimedean.ThetaFamily.OrderedGraphIdealFibre
import RequestProject.Archimedean.ThetaFamily.OriginalOrderedKernelTensorStep

/-!
# The actual ordered head insertion row on a geometric parameter fibre

The coefficient is the original remaining iterated-kernel tail. Smoothness
provides the original graph-ideal frame, and the accepted iterated-kernel
construction provides the coefficient frame. The original whole-fibre ideal
map itself discharges the generic comparison's IsIso input. All genuine
common frames are constructed internally. Repeated points and collision
loci are retained. The quotient comparison is the actual cokernel comparison,
and the middle component is the identity on the pulled original tail. There
is no cohomology or vanishing premise.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]

/-- The actual ordered head insertion pulls back to the original point
insertion with coefficient the pulled original tail. Every frame and exact
ideal-map invertibility input of the generic comparison is discharged here. -/
def orderedHeadInsertionPullbackShortComplexIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    let π := orderedProjection C σ (r + 1)
    let M := iteratedKernel π (orderedCoefficient C σ (r + 1) E)
      (orderedSections C σ (r + 1)).tail
    let s := graphOver (complexFibreMap C σ)
      (orderedParameterPoint C σ (r + 1) 0)
      (orderedParameterPoint_over C σ (r + 1) 0)
    let j := orderedFibreMap C σ (r + 1) b hb
    let q := (orderedFibrePoint C σ (r + 1) b hb 0).val
    (insertionSequence s M).map (Scheme.Modules.pullback j) ≅
      insertionSequence q ((Scheme.Modules.pullback j).obj M) := by
  classical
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
  let j := orderedFibreMap C σ (r + 1) b hb
  let q := (orderedFibrePoint C σ (r + 1) b hb 0).val
  have hs : s ≫ π = 𝟙 (orderedParameters C σ (r + 1)).left :=
    graphOver_snd _ _ _
  letI : IsClosedImmersion s := familySection_closed π ⟨s, hs⟩
  letI : IsClosedImmersion q :=
    familySection_closed (complexFibreMap C σ) (orderedFibrePoint C σ (r + 1) b hb 0)
  let M := iteratedKernel π A ss
  have hI : LocallyRankOne s.ker.toModules :=
    invertibleIdeal_toModules_locallyRankOne s.ker
      (smoothCurveSection_idealIsInvertible π s hs)
  have hM : LocallyRankOne M :=
    iteratedKernel_locallyRankOne π A (pullback_locallyRankOne _ E hE) ss
  have hsq : q ≫ j = b ≫ s := orderedFibrePoint_graph C σ (r + 1) b hb 0
  letI : IsIso (originalClosedIdealPullbackMap q b j s hsq) :=
    orderedGraphIdealFibreMap_isIso C σ (r + 1) b hb 0
  have hN : LocallyRankOne ((Scheme.Modules.pullback j).obj M) :=
    pullback_locallyRankOne j M hM
  have hJ : LocallyRankOne q.ker.toModules :=
    locallyRankOne_of_iso (asIso (originalClosedIdealPullbackMap q b j s hsq)).symm
      (pullback_locallyRankOne j s.ker.toModules hI)
  have hI0 := hI
  have hM0 := hM
  choose UI hxI tI using hI0
  choose UM hxM tM using hM0
  let U : orderedTotal C σ (r + 1) → (orderedTotal C σ (r + 1)).Opens :=
    fun x => UI x ⊓ UM x
  let IFrame (x : orderedTotal C σ (r + 1)) : ModuleTrivialOn s.ker.toModules (U x) :=
    (lineCoordinatesOfRestrictionIso (tI x).some).mono inf_le_left
  let MFrame (x : orderedTotal C σ (r + 1)) : ModuleTrivialOn M (U x) :=
    (lineCoordinatesOfRestrictionIso (tM x).some).mono inf_le_right
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxI x, hxM x⟩
  change (insertionSequence s M).map (Scheme.Modules.pullback j) ≅
    insertionSequence q ((Scheme.Modules.pullback j).obj M)
  exact originalInsertionPullbackShortComplexIso q b j s hsq M hI hM hJ hN
    U IFrame MFrame hU

/-- The comparison leaves the pulled original tail literally unchanged. -/
theorem orderedHeadInsertionPullbackShortComplexIso_middle
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (r : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ (r + 1)).left)
    (hb : b ≫ (orderedParameters C σ (r + 1)).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    let π := orderedProjection C σ (r + 1)
    let M := iteratedKernel π (orderedCoefficient C σ (r + 1) E)
      (orderedSections C σ (r + 1)).tail
    let j := orderedFibreMap C σ (r + 1) b hb
    (orderedHeadInsertionPullbackShortComplexIso C σ r b hb hSmooth E hE).hom.τ₂ =
      𝟙 ((Scheme.Modules.pullback j).obj M) := by
  rfl

end ArithCoh.Archimedean.ThetaFamily
