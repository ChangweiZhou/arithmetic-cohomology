import RequestProject.Archimedean.ThetaFamily.FixedOrderedInsertionPullback
import RequestProject.DRR.Divisor.InsertionKernelRestrictionCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Inclusion-normalized iteration on ONE fixed ordered parameter space

SOURCE-ONLY, UNCOMPILED. Every recursive tail remains on orderedTotal C σ n
and orderedParameters C σ n. The target coefficient is literally j* A.
Coefficient transport is the accepted adjunction-unit/kernel.mapIso transport.
The actual original composite inclusion determines the cokernel comparison.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

/-- Coefficient transport preserves the actual adjunction-kernel inclusion. -/
theorem twistDownIsoOfIso_insertion_inclusion
    {X D : Scheme.{0}} (q : D ⟶ X) {N P : X.Modules} (e : N ≅ P) :
    (twistDownIsoOfIso q e).hom ≫ (insertionSequence q P).f =
      (insertionSequence q N).f ≫ e.hom := by
  simp only [twistDownIsoOfIso, ShortComplex.kernelSequence,
    kernel.mapIso_hom, kernel.map, kernel.lift_ι]

variable {K : Type} [Field K] [NumberField K]

/-- The literal i-th graph section on the fixed n-parameter family. -/
def fixedOrderedGraphSection
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ) (i : Fin n) :
    FamilySection (orderedProjection C σ n) :=
  ⟨graphOver (complexFibreMap C σ) (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i),
    graphOver_snd (complexFibreMap C σ) (orderedParameterPoint C σ n i)
      (orderedParameterPoint_over C σ n i)⟩

/-- An arbitrary list of coordinates, always on the SAME original total space. -/
def fixedOrderedGraphSections
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (ii : List (Fin n)) : List (FamilySection (orderedProjection C σ n)) :=
  ii.map (fixedOrderedGraphSection C σ n)

/-- The original points selected by those same parameter coordinates. -/
def fixedOrderedPointSections
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _) (ii : List (Fin n)) :
    List (FamilySection (complexFibreMap C σ)) :=
  ii.map (orderedFibrePoint C σ n b hb)

/-- The accepted full orderedSections is exactly the all-indices list here. -/
theorem fixedOrderedGraphSections_all
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ) :
    fixedOrderedGraphSections C σ n (List.ofFn (fun i : Fin n => i)) =
      orderedSections C σ n := by
  simp only [fixedOrderedGraphSections, List.map_ofFn, orderedSections]
  rfl

/-- The corresponding target list is the actual original ordered point list. -/
theorem fixedOrderedPointSections_all
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _) :
    fixedOrderedPointSections C σ n b hb (List.ofFn (fun i : Fin n => i)) =
      List.ofFn (orderedFibrePoint C σ n b hb) := by
  simp only [fixedOrderedPointSections, List.map_ofFn]
  rfl

/-- Construct the actual iterated-kernel comparison AND its full literal
inclusion equation. The recursive comparison is produced internally. -/
def fixedOrderedIteratedKernelComparison
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    {e : F.obj (iteratedKernel (orderedProjection C σ n) A
        (fixedOrderedGraphSections C σ n ii)) ≅
      iteratedKernel (complexFibreMap C σ) (F.obj A)
        (fixedOrderedPointSections C σ n b hb ii) //
      e.hom ≫ iteratedInclusion (complexFibreMap C σ) (F.obj A)
          (fixedOrderedPointSections C σ n b hb ii) =
        F.map (iteratedInclusion (orderedProjection C σ n) A
          (fixedOrderedGraphSections C σ n ii))} := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (orderedProjection C σ n) :=
    MorphismProperty.pullback_snd _ _ (inferInstance :
      SmoothOfRelativeDimension 1 (complexFibreMap C σ))
  let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
  induction ii with
  | nil =>
      refine ⟨Iso.refl (F.obj A), ?_⟩
      change 𝟙 (F.obj A) ≫ 𝟙 (F.obj A) = F.map (𝟙 A)
      exact (Category.comp_id (𝟙 (F.obj A))).trans (F.map_id A).symm
  | cons i ii ih =>
      let M := iteratedKernel (orderedProjection C σ n) A
        (fixedOrderedGraphSections C σ n ii)
      let N := iteratedKernel (complexFibreMap C σ) (F.obj A)
        (fixedOrderedPointSections C σ n b hb ii)
      have hM : LocallyRankOne M :=
        iteratedKernel_locallyRankOne (orderedProjection C σ n) A hA
          (fixedOrderedGraphSections C σ n ii)
      let s := (fixedOrderedGraphSection C σ n i).val
      let q := (orderedFibrePoint C σ n b hb i).val
      let e₀ : F.obj (twistDown s M) ≅ twistDown q (F.obj M) :=
        fixedOrderedInsertionPullbackKernelIso C σ n b hb hSmooth i M hM
      let e₁ : twistDown q (F.obj M) ≅ twistDown q N := twistDownIsoOfIso q ih.val
      refine ⟨e₀ ≪≫ e₁, ?_⟩
      change (e₀.hom ≫ e₁.hom) ≫
        ((insertionSequence q N).f ≫ iteratedInclusion (complexFibreMap C σ)
          (F.obj A) (fixedOrderedPointSections C σ n b hb ii)) =
        F.map ((insertionSequence s M).f ≫
          iteratedInclusion (orderedProjection C σ n) A
            (fixedOrderedGraphSections C σ n ii))
      have he₀ : e₀.hom ≫ (insertionSequence q (F.obj M)).f =
          F.map (insertionSequence s M).f :=
        fixedOrderedInsertionPullbackKernelIso_inclusion C σ n b hb hSmooth i M hM
      have he₁ : e₁.hom ≫ (insertionSequence q N).f =
          (insertionSequence q (F.obj M)).f ≫ ih.val.hom :=
        twistDownIsoOfIso_insertion_inclusion q ih.val
      calc
        _ = e₀.hom ≫ (e₁.hom ≫ (insertionSequence q N).f) ≫
            iteratedInclusion (complexFibreMap C σ) (F.obj A)
              (fixedOrderedPointSections C σ n b hb ii) := by
          simp only [Category.assoc]
        _ = (e₀.hom ≫ (insertionSequence q (F.obj M)).f) ≫
            (ih.val.hom ≫ iteratedInclusion (complexFibreMap C σ) (F.obj A)
              (fixedOrderedPointSections C σ n b hb ii)) := by
          rw [he₁]
          simp only [Category.assoc]
        _ = F.map (insertionSequence s M).f ≫
            F.map (iteratedInclusion (orderedProjection C σ n) A
              (fixedOrderedGraphSections C σ n ii)) := by
          rw [he₀, ih.property]
        _ = _ := (F.map_comp _ _).symm

/-- First component of the internally constructed normalized comparison. -/
def fixedOrderedIteratedKernelIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.obj (iteratedKernel (orderedProjection C σ n) A
      (fixedOrderedGraphSections C σ n ii)) ≅
    iteratedKernel (complexFibreMap C σ) (F.obj A)
      (fixedOrderedPointSections C σ n b hb ii) :=
  (fixedOrderedIteratedKernelComparison C σ n b hb hSmooth A hA ii).val

/-- The full original inclusion is preserved, not just its kernel object. -/
theorem fixedOrderedIteratedKernelIso_inclusion
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    (fixedOrderedIteratedKernelIso C σ n b hb hSmooth A hA ii).hom ≫
        iteratedInclusion (complexFibreMap C σ) (F.obj A)
          (fixedOrderedPointSections C σ n b hb ii) =
      F.map (iteratedInclusion (orderedProjection C σ n) A
        (fixedOrderedGraphSections C σ n ii)) :=
  (fixedOrderedIteratedKernelComparison C σ n b hb hSmooth A hA ii).property

/-- The actual pulled original cokernel, using actual left-adjoint preservation. -/
def fixedOrderedIteratedCokernelIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.obj (cokernel (iteratedInclusion (orderedProjection C σ n) A
      (fixedOrderedGraphSections C σ n ii))) ≅
    cokernel (iteratedInclusion (complexFibreMap C σ) (F.obj A)
      (fixedOrderedPointSections C σ n b hb ii)) := by
  let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
  let u := iteratedInclusion (orderedProjection C σ n) A
    (fixedOrderedGraphSections C σ n ii)
  let v := iteratedInclusion (complexFibreMap C σ) (F.obj A)
    (fixedOrderedPointSections C σ n b hb ii)
  exact PreservesCokernel.iso F u ≪≫
    cokernel.mapIso (F.map u) v
      (fixedOrderedIteratedKernelIso C σ n b hb hSmooth A hA ii) (Iso.refl (F.obj A))
      (by simpa only [Iso.refl_hom, Category.comp_id] using
        (fixedOrderedIteratedKernelIso_inclusion C σ n b hb hSmooth A hA ii).symm)

/-- The cokernel comparison is fixed by the original cokernel projection. -/
theorem fixedOrderedIteratedCokernelIso_projection
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.map (cokernel.π (iteratedInclusion (orderedProjection C σ n) A
        (fixedOrderedGraphSections C σ n ii))) ≫
        (fixedOrderedIteratedCokernelIso C σ n b hb hSmooth A hA ii).hom =
      cokernel.π (iteratedInclusion (complexFibreMap C σ) (F.obj A)
        (fixedOrderedPointSections C σ n b hb ii)) := by
  dsimp only [fixedOrderedIteratedCokernelIso]
  simp only [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc, Iso.refl_hom,
    Category.id_comp]

/-- Transport the full normalized package across the explicit all-indices
list equality only once, keeping its iso and inclusion equation together. -/
def fullOrderedIteratedKernelComparison
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    {e : F.obj (iteratedKernel (orderedProjection C σ n) A (orderedSections C σ n)) ≅
      iteratedKernel (complexFibreMap C σ) (F.obj A)
        (List.ofFn (orderedFibrePoint C σ n b hb)) //
      e.hom ≫ iteratedInclusion (complexFibreMap C σ) (F.obj A)
          (List.ofFn (orderedFibrePoint C σ n b hb)) =
        F.map (iteratedInclusion (orderedProjection C σ n) A (orderedSections C σ n))} := by
  let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
  let P (ss : List (FamilySection (orderedProjection C σ n)))
      (tt : List (FamilySection (complexFibreMap C σ))) :=
    {e : F.obj (iteratedKernel (orderedProjection C σ n) A ss) ≅
      iteratedKernel (complexFibreMap C σ) (F.obj A) tt //
      e.hom ≫ iteratedInclusion (complexFibreMap C σ) (F.obj A) tt =
        F.map (iteratedInclusion (orderedProjection C σ n) A ss)}
  have h : P (fixedOrderedGraphSections C σ n (List.ofFn (fun i : Fin n => i)))
      (fixedOrderedPointSections C σ n b hb (List.ofFn (fun i : Fin n => i))) :=
    fixedOrderedIteratedKernelComparison C σ n b hb hSmooth A hA
      (List.ofFn (fun i : Fin n => i))
  exact Eq.mp (congrArg₂ P (fixedOrderedGraphSections_all C σ n)
    (fixedOrderedPointSections_all C σ n b hb)) h

/-- Full accepted ordered graph family, with the literal pulled original coefficient. -/
def fullOrderedIteratedKernelIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.obj (iteratedKernel (orderedProjection C σ n) A (orderedSections C σ n)) ≅
      iteratedKernel (complexFibreMap C σ) (F.obj A)
        (List.ofFn (orderedFibrePoint C σ n b hb)) :=
  (fullOrderedIteratedKernelComparison C σ n b hb hSmooth A hA).val

/-- Literal inclusion equation for the full accepted orderedSections. -/
theorem fullOrderedIteratedKernelIso_inclusion
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    (fullOrderedIteratedKernelIso C σ n b hb hSmooth A hA).hom ≫
        iteratedInclusion (complexFibreMap C σ) (F.obj A)
          (List.ofFn (orderedFibrePoint C σ n b hb)) =
      F.map (iteratedInclusion (orderedProjection C σ n) A (orderedSections C σ n)) :=
  (fullOrderedIteratedKernelComparison C σ n b hb hSmooth A hA).property

/-- The original full ordered inclusion's actual cokernel specializes. -/
def fullOrderedIteratedCokernelIso
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.obj (cokernel (iteratedInclusion (orderedProjection C σ n) A
      (orderedSections C σ n))) ≅
      cokernel (iteratedInclusion (complexFibreMap C σ) (F.obj A)
        (List.ofFn (orderedFibrePoint C σ n b hb))) := by
  let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
  let u := iteratedInclusion (orderedProjection C σ n) A (orderedSections C σ n)
  let v := iteratedInclusion (complexFibreMap C σ) (F.obj A)
    (List.ofFn (orderedFibrePoint C σ n b hb))
  exact PreservesCokernel.iso F u ≪≫
    cokernel.mapIso (F.map u) v
      (fullOrderedIteratedKernelIso C σ n b hb hSmooth A hA) (Iso.refl (F.obj A))
      (by simpa only [Iso.refl_hom, Category.comp_id] using
        (fullOrderedIteratedKernelIso_inclusion C σ n b hb hSmooth A hA).symm)

/-- The full quotient is normalized by its literal original projection. -/
theorem fullOrderedIteratedCokernelIso_projection
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A) :
    let F := Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
    F.map (cokernel.π (iteratedInclusion (orderedProjection C σ n) A
        (orderedSections C σ n))) ≫
        (fullOrderedIteratedCokernelIso C σ n b hb hSmooth A hA).hom =
      cokernel.π (iteratedInclusion (complexFibreMap C σ) (F.obj A)
        (List.ofFn (orderedFibrePoint C σ n b hb))) := by
  dsimp only [fullOrderedIteratedCokernelIso]
  simp only [Iso.trans_hom, ← Category.assoc, PreservesCokernel.π_iso_hom,
    cokernel.mapIso_hom, cokernel.map, cokernel.π_desc, Iso.refl_hom,
    Category.id_comp]

end ArithCoh.Archimedean.ThetaFamily
