import RequestProject.Archimedean.ThetaFamily.FixedOrderedIteratedSpecialization
import RequestProject.DRR.Divisor.DoubleInsertionCokernel

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Both literal original cokernel-filtration arrows under specialization

SOURCE-ONLY, UNCOMPILED. The tail remains on the same fixed n-parameter base.
The head quotient, total quotient and tail quotient are actual cokernels.
Their comparisons are normalized by their actual projections. The two arrow
squares are derived from those projections, using preserved cokernel colimits.
No kernel/exactness preservation or independent arrow comparison is assumed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
    (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (i : Fin n) (ii : List (Fin n))

local notation "F" => Scheme.Modules.pullback (orderedFibreMap C σ n b hb)
local notation "M" => iteratedKernel (orderedProjection C σ n) A
  (fixedOrderedGraphSections C σ n ii)
local notation "N" => iteratedKernel (complexFibreMap C σ) (Functor.obj F A)
  (fixedOrderedPointSections C σ n b hb ii)
local notation "s" => Subtype.val (fixedOrderedGraphSection C σ n i)
local notation "q" => Subtype.val (orderedFibrePoint C σ n b hb i)
local notation "u₀" => ShortComplex.f (insertionSequence s M)
local notation "v₀" => iteratedInclusion (orderedProjection C σ n) A
  (fixedOrderedGraphSections C σ n ii)
local notation "u₁" => ShortComplex.f (insertionSequence q N)
local notation "v₁" => iteratedInclusion (complexFibreMap C σ) (Functor.obj F A)
  (fixedOrderedPointSections C σ n b hb ii)
local notation "eTail" => fixedOrderedIteratedKernelIso C σ n b hb hSmooth A hA ii
local notation "eWhole" => fixedOrderedIteratedKernelIso C σ n b hb hSmooth A hA (i :: ii)
local notation "cTail" => fixedOrderedIteratedCokernelIso C σ n b hb hSmooth A hA ii
local notation "cWhole" => fixedOrderedIteratedCokernelIso C σ n b hb hSmooth A hA (i :: ii)

/-- The internally constructed whole/tail comparisons preserve the literal
first insertion. Cancellation uses the target original tail inclusion only. -/
theorem fixedOrderedIteratedKernelIso_head_inclusion :
    (eWhole).hom ≫ u₁ = (F).map u₀ ≫ (eTail).hom := by
  have hwhole := fixedOrderedIteratedKernelIso_inclusion
    C σ n b hb hSmooth A hA (i :: ii)
  change (eWhole).hom ≫ (u₁ ≫ v₁) = (F).map (u₀ ≫ v₀) at hwhole
  have htail : (eTail).hom ≫ v₁ = (F).map v₀ :=
    fixedOrderedIteratedKernelIso_inclusion C σ n b hb hSmooth A hA ii
  apply (cancel_mono v₁).1
  calc
    ((eWhole).hom ≫ u₁) ≫ v₁ = (F).map (u₀ ≫ v₀) := by
      simpa only [Category.assoc] using hwhole
    _ = ((F).map u₀ ≫ (eTail).hom) ≫ v₁ := by
      rw [Functor.map_comp, Category.assoc, htail]

/-- Actual head-step cokernel comparison, with actual specialized tail coefficient. -/
def fixedOrderedHeadCokernelIso :
    (F).obj (cokernel u₀) ≅ cokernel u₁ :=
  PreservesCokernel.iso F u₀ ≪≫
    cokernel.mapIso ((F).map u₀) u₁ eWhole eTail
      (fixedOrderedIteratedKernelIso_head_inclusion C σ n b hb hSmooth A hA i ii).symm

/-- Head quotient normalization retains the constructed genuine tail comparison. -/
theorem fixedOrderedHeadCokernelIso_projection :
    (F).map (cokernel.π u₀) ≫
        (fixedOrderedHeadCokernelIso C σ n b hb hSmooth A hA i ii).hom =
      (eTail).hom ≫ cokernel.π u₁ := by
  simp only [fixedOrderedHeadCokernelIso, Iso.trans_hom, ← Category.assoc,
    PreservesCokernel.π_iso_hom, cokernel.mapIso_hom, cokernel.map, cokernel.π_desc]

/-- The first of the two ORIGINAL cokernel-filtration maps is preserved. -/
theorem fixedOrderedCokernelFiltration_first :
    (fixedOrderedHeadCokernelIso C σ n b hb hSmooth A hA i ii).hom ≫
        (cokernelFiltration u₁ v₁).f =
      (F).map (cokernelFiltration u₀ v₀).f ≫ (cWhole).hom := by
  have hhead := fixedOrderedHeadCokernelIso_projection C σ n b hb hSmooth A hA i ii
  have hwhole := fixedOrderedIteratedCokernelIso_projection
    C σ n b hb hSmooth A hA (i :: ii)
  change (F).map (cokernel.π (u₀ ≫ v₀)) ≫ (cWhole).hom =
    cokernel.π (u₁ ≫ v₁) at hwhole
  have htail := fixedOrderedIteratedKernelIso_inclusion C σ n b hb hSmooth A hA ii
  apply Cofork.IsColimit.hom_ext
    (isColimitOfHasCokernelOfPreservesColimit F u₀)
  change (F).map (cokernel.π u₀) ≫ _ = (F).map (cokernel.π u₀) ≫ _
  calc
    _ = (eTail).hom ≫
        (cokernel.π u₁ ≫ (cokernelFiltration u₁ v₁).f) := by
      rw [← Category.assoc, hhead, Category.assoc]
    _ = (eTail).hom ≫ (v₁ ≫ cokernel.π (u₁ ≫ v₁)) := by
      rw [cokernelFiltration_first_π]
    _ = (F).map v₀ ≫ cokernel.π (u₁ ≫ v₁) := by
      rw [← Category.assoc, htail]
    _ = (F).map v₀ ≫
        ((F).map (cokernel.π (u₀ ≫ v₀)) ≫ (cWhole).hom) := by rw [hwhole]
    _ = (F).map (v₀ ≫ cokernel.π (u₀ ≫ v₀)) ≫ (cWhole).hom := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (F).map (cokernel.π u₀ ≫ (cokernelFiltration u₀ v₀).f) ≫
        (cWhole).hom := by rw [cokernelFiltration_first_π]
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

/-- The second of the two ORIGINAL cokernel-filtration maps is preserved. -/
theorem fixedOrderedCokernelFiltration_second :
    (cWhole).hom ≫ (cokernelFiltration u₁ v₁).g =
      (F).map (cokernelFiltration u₀ v₀).g ≫ (cTail).hom := by
  have hwhole := fixedOrderedIteratedCokernelIso_projection
    C σ n b hb hSmooth A hA (i :: ii)
  change (F).map (cokernel.π (u₀ ≫ v₀)) ≫ (cWhole).hom =
    cokernel.π (u₁ ≫ v₁) at hwhole
  have htail := fixedOrderedIteratedCokernelIso_projection C σ n b hb hSmooth A hA ii
  apply Cofork.IsColimit.hom_ext
    (isColimitOfHasCokernelOfPreservesColimit F (u₀ ≫ v₀))
  change (F).map (cokernel.π (u₀ ≫ v₀)) ≫ _ =
    (F).map (cokernel.π (u₀ ≫ v₀)) ≫ _
  calc
    _ = cokernel.π (u₁ ≫ v₁) ≫ (cokernelFiltration u₁ v₁).g := by
      rw [← Category.assoc, hwhole]
    _ = cokernel.π v₁ := by rw [cokernelFiltration_second_π]
    _ = (F).map (cokernel.π v₀) ≫ (cTail).hom := htail.symm
    _ = (F).map (cokernel.π (u₀ ≫ v₀) ≫ (cokernelFiltration u₀ v₀).g) ≫
        (cTail).hom := by rw [cokernelFiltration_second_π]
    _ = _ := by simp only [Functor.map_comp, Category.assoc]

/-- The actual original filtration specializes with BOTH original arrows and
with the already constructed actual whole and tail quotient comparisons. -/
def fixedOrderedCokernelFiltrationIso :
    (cokernelFiltration u₀ v₀).map F ≅ cokernelFiltration u₁ v₁ :=
  ShortComplex.isoMk
    (fixedOrderedHeadCokernelIso C σ n b hb hSmooth A hA i ii)
    cWhole cTail
    (fixedOrderedCokernelFiltration_first C σ n b hb hSmooth A hA i ii)
    (fixedOrderedCokernelFiltration_second C σ n b hb hSmooth A hA i ii)

end ArithCoh.Archimedean.ThetaFamily
