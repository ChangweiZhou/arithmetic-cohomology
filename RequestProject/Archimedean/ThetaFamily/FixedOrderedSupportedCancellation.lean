import RequestProject.Archimedean.ThetaFamily.FixedOrderedSupportedComparison

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Genuine cancellation isomorphisms for the original supported cokernel

SOURCE ONLY, UNCOMPILED. Every carrier below is the original categorical
cokernel Q, its actual scheme-module pullback, or its actual pushforward.
These isomorphisms specify the two sides of the still-open projection-mate
normalization. This file DOES NOT identify the family mate with the
constructed transport isomorphism.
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

/-- Pull back the actual supported-cokernel isomorphism and then use exactly
the original right component of the insertion row. -/
def fixedOrderedQuotientPulledSupportIso :
    (Scheme.Modules.pullback j).obj Q ≅ restrictQuot q N := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsClosedImmersion s := familySection_closed π ⟨s, graphOver_snd _ _ _⟩
  exact (Scheme.Modules.pullback j).mapIso (insertionSupportedQuotientIso s M hM) ≪≫
    fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM

/-- The actual cokernel projection becomes the original point restriction
unit, retaining the original scalar/sheaf maps throughout. -/
theorem fixedOrderedQuotientPulledSupportIso_projection :
    (Scheme.Modules.pullback j).map (cokernel.π (insertionSequence s M).f) ≫
      (fixedOrderedQuotientPulledSupportIso C σ n b hb hSmooth i M hM).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsClosedImmersion s := familySection_closed π ⟨s, graphOver_snd _ _ _⟩
  change (Scheme.Modules.pullback j).map (cokernel.π (insertionSequence s M).f) ≫
      (Scheme.Modules.pullback j).map (insertionSupportedQuotientIso s M hM).hom ≫
      (fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM).hom = _
  rw [← Category.assoc, ← Functor.map_comp, insertionSupportedQuotientIso_π]
  exact fixedOrderedSupportedRowIso_unit C σ n b hb hSmooth i M hM

/-- Source cancellation b* π_* Q ≅ b* s*M through the literal section
identity s ≫ π = id. -/
def fixedOrderedQuotientSourceCancelIso :
    (Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward π).obj Q) ≅
      (Scheme.Modules.pullback b).obj L := by
  letI : IsProper f := complexFibreMap_isProper C σ
  letI : IsClosedImmersion s := familySection_closed π ⟨s, graphOver_snd _ _ _⟩
  exact (Scheme.Modules.pullback b).mapIso
    ((Scheme.Modules.pushforward π).mapIso (insertionSupportedQuotientIso s M hM) ≪≫
      (Scheme.Modules.pushforwardComp s π).app L ≪≫
      (Scheme.Modules.pushforwardCongr (graphOver_snd f
        (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i))).app L ≪≫
      (Scheme.Modules.pushforwardId (orderedParameters C σ n).left).app L)

/-- Target cancellation f_* j* Q ≅ q* j*M through the actual point section
identity q ≫ f = id. -/
def fixedOrderedQuotientTargetCancelIso :
    (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback j).obj Q) ≅
      (Scheme.Modules.pullback q).obj N :=
  (Scheme.Modules.pushforward f).mapIso
      (fixedOrderedQuotientPulledSupportIso C σ n b hb hSmooth i M hM) ≪≫
    (Scheme.Modules.pushforwardComp q f).app ((Scheme.Modules.pullback q).obj N) ≪≫
    (Scheme.Modules.pushforwardCongr (orderedFibrePoint C σ n b hb i).property).app
      ((Scheme.Modules.pullback q).obj N) ≪≫
    (Scheme.Modules.pushforwardId (Spec (CommRingCat.of ℂ))).app
      ((Scheme.Modules.pullback q).obj N)

/-- A constructed support/restriction transport between the original source
and target. Equality of its hom with the canonical PROJECTION mate remains
an explicit, unproved coherence boundary; it is not a premise here. -/
def fixedOrderedSupportedTransportIso :
    (Scheme.Modules.pullback b).obj ((Scheme.Modules.pushforward π).obj Q) ≅
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback j).obj Q) :=
  fixedOrderedQuotientSourceCancelIso C σ n b i M hM ≪≫
    fixedOrderedSupportRestrictionIso C σ n b hb i M ≪≫
    (fixedOrderedQuotientTargetCancelIso C σ n b hb hSmooth i M hM).symm

end ArithCoh.Archimedean.ThetaFamily
