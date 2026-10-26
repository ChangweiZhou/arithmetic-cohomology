import RequestProject.RelativeCanonical.ModuleSectionMateTransport
import RequestProject.Archimedean.ThetaFamily.FixedOrderedSupportedCancellation

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The canonical family comparison on the original one-step supported cokernel

SOURCE ONLY, UNCOMPILED. All prerequisites remain subject to their own gates.
The section-pasting identity is specialized to the actual graph and point.
The support and coefficient isomorphisms are the constructed original maps.
The resulting invertibility assertion is for the SAME canonical family mate.
No comparison equation or IsIso instance is a supplied hypothesis.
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
  (i : Fin n) (M : (orderedTotal C σ n).Modules) (hM : LocallyRankOne M)
local notation "s" => graphOver (complexFibreMap C σ)
  (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i)
local notation "j" => orderedFibreMap C σ n b hb
local notation "q" => Subtype.val (orderedFibrePoint C σ n b hb i)
local notation "π" => orderedProjection C σ n
local notation "f" => complexFibreMap C σ
local notation "N" => Functor.obj (Scheme.Modules.pullback j) M
local notation "L" => Functor.obj (Scheme.Modules.pullback s) M
local notation "Q" => cokernel (ShortComplex.f (insertionSequence s M))

/-- Original source/target cancellation normalizes the actual family mate.
The same n-parameter family, original cokernel and original scalar survive. -/
theorem fixedOrderedFamilyComparison_normalized :
    (moduleSquareComparison j π f b (orderedFibreMap_projection C σ n b hb)).app Q ≫
      (fixedOrderedQuotientTargetCancelIso C σ n b hb hSmooth i M hM).hom =
    (fixedOrderedQuotientSourceCancelIso C σ n b i M hM).hom ≫
      (fixedOrderedSupportRestrictionIso C σ n b hb i M).hom := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsClosedImmersion s := familySection_closed π ⟨s, graphOver_snd _ _ _⟩
  let e := insertionSupportedQuotientIso s M hM
  let r := fixedOrderedSupportRestrictionIso C σ n b hb i M
  have h := moduleSquareComparison_section_pasting_transport s π q f j b
    (graphOver_snd _ _ _) (orderedFibrePoint C σ n b hb i).property
    (orderedFibreMap_projection C σ n b hb)
    (orderedFibrePoint_graph C σ n b hb i).symm e r
  change (moduleSquareComparison j π f b (orderedFibreMap_projection C σ n b hb)).app Q ≫
      (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pullback j).map e.hom ≫
          fixedOrderedSupportMate C σ n b hb i M ≫
          (Scheme.Modules.pushforward q).map
            (fixedOrderedSupportRestrictionIso C σ n b hb i M).hom) ≫
      (moduleSectionPushforwardIso q f (orderedFibrePoint C σ n b hb i).property).hom.app
        ((Scheme.Modules.pullback q).obj N) =
    (Scheme.Modules.pullback b).map
      ((Scheme.Modules.pushforward π).map e.hom ≫
        (moduleSectionPushforwardIso s π (graphOver_snd _ _ _)).hom.app L) ≫
      (fixedOrderedSupportRestrictionIso C σ n b hb i M).hom at h
  rw [fixedOrderedSupportMate_normalized C σ n b hb hSmooth i M hM] at h
  simpa only [fixedOrderedQuotientTargetCancelIso,
    fixedOrderedQuotientPulledSupportIso, fixedOrderedQuotientSourceCancelIso,
    moduleSectionPushforwardIso, e, Iso.trans_hom, Functor.mapIso_hom,
    NatTrans.comp_app, Functor.map_comp, Category.assoc] using h

/-- The canonical mate equals the hom of the genuinely constructed support
transport; no independently chosen map is substituted for it. -/
theorem fixedOrderedFamilyComparison_eq_transport :
    (moduleSquareComparison j π f b (orderedFibreMap_projection C σ n b hb)).app Q =
      (fixedOrderedSupportedTransportIso C σ n b hb hSmooth i M hM).hom := by
  apply (cancel_mono
    (fixedOrderedQuotientTargetCancelIso C σ n b hb hSmooth i M hM).hom).1
  simpa only [fixedOrderedSupportedTransportIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id] using
      fixedOrderedFamilyComparison_normalized C σ n b hb hSmooth i M hM

include hSmooth hM in
/-- Invertibility is proved for the literal canonical family comparison on
its original supported cokernel, uniformly in the arbitrary graph index. -/
theorem fixedOrderedFamilyComparison_isIso :
    IsIso ((moduleSquareComparison j π f b
      (orderedFibreMap_projection C σ n b hb)).app Q) := by
  rw [fixedOrderedFamilyComparison_eq_transport C σ n b hb hSmooth i M hM]
  infer_instance

end ArithCoh.Archimedean.ThetaFamily
