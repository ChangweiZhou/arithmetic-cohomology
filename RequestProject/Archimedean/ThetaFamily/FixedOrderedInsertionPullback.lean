import RequestProject.Archimedean.ThetaFamily.OrderedHeadInsertionPullbackSequence

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Any original graph insertion on one fixed ordered parameter space

SOURCE-ONLY, UNCOMPILED. The accepted head argument is generalized only in its
index and coefficient: n, B, Y, π and the actual fibre map remain fixed. All
smooth-ideal and common-frame inputs are constructed internally from hSmooth
and genuine local rank one of M. No pullback preservation of kernels is used.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]

/-- The actual graph at arbitrary i and arbitrary genuine coefficient line. -/
def fixedOrderedInsertionPullbackShortComplexIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin n) (M : (orderedTotal C σ n).Modules) (hM : LocallyRankOne M) :
    let s := graphOver (complexFibreMap C σ)
      (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)
    let j := orderedFibreMap C σ n b hb
    let q := (orderedFibrePoint C σ n b hb i).val
    (insertionSequence s M).map (Scheme.Modules.pullback j) ≅
      insertionSequence q ((Scheme.Modules.pullback j).obj M) := by
  classical
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ n) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  let π := orderedProjection C σ n
  let s := graphOver (complexFibreMap C σ)
    (orderedParameterPoint C σ n i)
    (orderedParameterPoint_over C σ n i)
  let j := orderedFibreMap C σ n b hb
  let q := (orderedFibrePoint C σ n b hb i).val
  have hs : s ≫ π = 𝟙 (orderedParameters C σ n).left :=
    graphOver_snd _ _ _
  letI : IsClosedImmersion s := familySection_closed π ⟨s, hs⟩
  letI : IsClosedImmersion q :=
    familySection_closed (complexFibreMap C σ) (orderedFibrePoint C σ n b hb i)
  have hI : LocallyRankOne s.ker.toModules :=
    invertibleIdeal_toModules_locallyRankOne s.ker
      (smoothCurveSection_idealIsInvertible π s hs)
  have hsq : q ≫ j = b ≫ s := orderedFibrePoint_graph C σ n b hb i
  letI : IsIso (originalClosedIdealPullbackMap q b j s hsq) :=
    orderedGraphIdealFibreMap_isIso C σ n b hb i
  have hN : LocallyRankOne ((Scheme.Modules.pullback j).obj M) :=
    pullback_locallyRankOne j M hM
  have hJ : LocallyRankOne q.ker.toModules :=
    locallyRankOne_of_iso (asIso (originalClosedIdealPullbackMap q b j s hsq)).symm
      (pullback_locallyRankOne j s.ker.toModules hI)
  have hI0 := hI
  have hM0 := hM
  choose UI hxI tI using hI0
  choose UM hxM tM using hM0
  let U : orderedTotal C σ n → (orderedTotal C σ n).Opens :=
    fun x => UI x ⊓ UM x
  let IFrame (x : orderedTotal C σ n) : ModuleTrivialOn s.ker.toModules (U x) :=
    (lineCoordinatesOfRestrictionIso (tI x).some).mono inf_le_left
  let MFrame (x : orderedTotal C σ n) : ModuleTrivialOn M (U x) :=
    (lineCoordinatesOfRestrictionIso (tM x).some).mono inf_le_right
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxI x, hxM x⟩
  change (insertionSequence s M).map (Scheme.Modules.pullback j) ≅
    insertionSequence q ((Scheme.Modules.pullback j).obj M)
  exact originalInsertionPullbackShortComplexIso q b j s hsq M hI hM hJ hN
    U IFrame MFrame hU

/-- The middle component is literally the identity on the pulled coefficient. -/
theorem fixedOrderedInsertionPullbackShortComplexIso_middle
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin n) (M : (orderedTotal C σ n).Modules) (hM : LocallyRankOne M) :
    (fixedOrderedInsertionPullbackShortComplexIso C σ n b hb hSmooth i M hM).hom.τ₂ =
      𝟙 ((Scheme.Modules.pullback (orderedFibreMap C σ n b hb)).obj M) := by
  rfl

/-- Extract exactly the first component of the actual short-complex comparison. -/
def fixedOrderedInsertionPullbackKernelIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin n) (M : (orderedTotal C σ n).Modules) (hM : LocallyRankOne M) :
    let s := graphOver (complexFibreMap C σ) (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)
    let j := orderedFibreMap C σ n b hb
    let q := (orderedFibrePoint C σ n b hb i).val
    (Scheme.Modules.pullback j).obj (twistDown s M) ≅
      twistDown q ((Scheme.Modules.pullback j).obj M) :=
  ShortComplex.π₁.mapIso
    (fixedOrderedInsertionPullbackShortComplexIso C σ n b hb hSmooth i M hM)

/-- Literal inclusion normalization, with no extra comparison assumption. -/
theorem fixedOrderedInsertionPullbackKernelIso_inclusion
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (i : Fin n) (M : (orderedTotal C σ n).Modules) (hM : LocallyRankOne M) :
    let s := graphOver (complexFibreMap C σ) (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)
    let j := orderedFibreMap C σ n b hb
    let q := (orderedFibrePoint C σ n b hb i).val
    (fixedOrderedInsertionPullbackKernelIso C σ n b hb hSmooth i M hM).hom ≫
        (insertionSequence q ((Scheme.Modules.pullback j).obj M)).f =
      (Scheme.Modules.pullback j).map (insertionSequence s M).f := by
  have h := (fixedOrderedInsertionPullbackShortComplexIso
    C σ n b hb hSmooth i M hM).hom.comm₁₂
  simpa only [fixedOrderedInsertionPullbackKernelIso, Functor.mapIso_hom,
    fixedOrderedInsertionPullbackShortComplexIso_middle, Category.comp_id] using h

end ArithCoh.Archimedean.ThetaFamily
