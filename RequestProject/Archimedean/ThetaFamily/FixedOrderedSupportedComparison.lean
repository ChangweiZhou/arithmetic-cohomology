import RequestProject.RelativeCanonical.ModuleSquareUnitNormalization
import RequestProject.Archimedean.ThetaFamily.FixedOrderedInsertionPullback

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The canonical support mate is the original ordered quotient-row map

SOURCE ONLY, UNCOMPILED. This is the support-square normalization, not yet
the family comparison for the projection π. The canonical support mate
j* s_* (s*M) → q_* b* (s*M) is compared to the actual right component of
the original insertion row. Its inverse is constructed from that row and
the original coefficient-restriction isomorphism.

The one canceled unit is proved epi using the accepted closed-immersion
unit theorem for the genuine line M, then actual pullback preservation of
epis. No arbitrary adjunction unit is assumed epi, and no projection
pushforward is asserted to preserve that epi.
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
local notation "h" => orderedFibrePoint_graph C σ n b hb i
local notation "N" => Functor.obj (Scheme.Modules.pullback j) M
local notation "L" => Functor.obj (Scheme.Modules.pullback s) M

/-- The actual coefficient restriction comparison b* s*M ≅ q* j*M.
The inverse is exactly the pullback square whose mate is used below. -/
def fixedOrderedSupportRestrictionIso :
    (Scheme.Modules.pullback b).obj L ≅ (Scheme.Modules.pullback q).obj N :=
  ((moduleSquarePullbackIso b s q j (h).symm).app M).symm

/-- The literal canonical support mate, with no supplied comparison map. -/
def fixedOrderedSupportMate :
    (Scheme.Modules.pullback j).obj (restrictQuot s M) ⟶
      (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback b).obj L) :=
  (moduleSquareComparison b s q j (h).symm).app L

/-- Extract the actual third component of the original insertion-row iso. -/
def fixedOrderedSupportedRowIso :
    (Scheme.Modules.pullback j).obj (restrictQuot s M) ≅ restrictQuot q N :=
  ShortComplex.π₃.mapIso
    (fixedOrderedInsertionPullbackShortComplexIso C σ n b hb hSmooth i M hM)

/-- The right component preserves the original units; the middle is identity. -/
theorem fixedOrderedSupportedRowIso_unit :
    (Scheme.Modules.pullback j).map
        ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) ≫
      (fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N := by
  have hrow := (fixedOrderedInsertionPullbackShortComplexIso
    C σ n b hb hSmooth i M hM).hom.comm₂₃
  simpa only [fixedOrderedSupportedRowIso, Functor.mapIso_hom,
    fixedOrderedInsertionPullbackShortComplexIso_middle, Category.id_comp] using hrow.symm

/-- The canonical support mate, followed by the actual coefficient
restriction map, has precisely the same unit triangle as the original row. -/
theorem fixedOrderedSupportMate_unit :
    (Scheme.Modules.pullback j).map
        ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) ≫
      fixedOrderedSupportMate C σ n b hb i M ≫
      (Scheme.Modules.pushforward q).map
        (fixedOrderedSupportRestrictionIso C σ n b hb i M).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app N := by
  exact moduleSquareComparison_unit_normalized b s q j (h).symm M

include hM in
/-- This specific pulled unit is epi: the graph is closed and M is a genuine
line. No corresponding assertion is made after projection pushforward. -/
theorem fixedOrderedPulledRestrictionUnit_epi :
    Epi ((Scheme.Modules.pullback j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M)) := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : IsClosedImmersion s := familySection_closed (orderedProjection C σ n)
    ⟨s, graphOver_snd _ _ _⟩
  letI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M) :=
    closedImmersion_unit_epi s M hM
  infer_instance

/-- The canonical support mate is identified with the ORIGINAL row after
its genuine coefficient restriction map; no map equation is a premise. -/
theorem fixedOrderedSupportMate_normalized :
    fixedOrderedSupportMate C σ n b hb i M ≫
        (Scheme.Modules.pushforward q).map
          (fixedOrderedSupportRestrictionIso C σ n b hb i M).hom =
      (fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM).hom := by
  letI := fixedOrderedPulledRestrictionUnit_epi C σ n b hb i M hM
  apply (cancel_epi ((Scheme.Modules.pullback j).map
    ((Scheme.Modules.pullbackPushforwardAdjunction s).unit.app M))).1
  exact (fixedOrderedSupportMate_unit C σ n b hb i M).trans
    (fixedOrderedSupportedRowIso_unit C σ n b hb hSmooth i M hM).symm

/-- A genuine inverse for the canonical support mate, assembled from the
original row and the inverse of the original coefficient restriction. -/
def fixedOrderedSupportMateIso :
    (Scheme.Modules.pullback j).obj (restrictQuot s M) ≅
      (Scheme.Modules.pushforward q).obj ((Scheme.Modules.pullback b).obj L) :=
  fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM ≪≫
    ((Scheme.Modules.pushforward q).mapIso
      (fixedOrderedSupportRestrictionIso C σ n b hb i M)).symm

/-- The constructed isomorphism has the SAME canonical mate as its hom. -/
theorem fixedOrderedSupportMateIso_hom :
    (fixedOrderedSupportMateIso C σ n b hb hSmooth i M hM).hom =
      fixedOrderedSupportMate C σ n b hb i M := by
  let e := (Scheme.Modules.pushforward q).mapIso
    (fixedOrderedSupportRestrictionIso C σ n b hb i M)
  apply (cancel_mono e.hom).1
  change ((fixedOrderedSupportedRowIso C σ n b hb hSmooth i M hM).hom ≫ e.inv) ≫
      e.hom = fixedOrderedSupportMate C σ n b hb i M ≫ e.hom
  rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact (fixedOrderedSupportMate_normalized C σ n b hb hSmooth i M hM).symm

include hSmooth hM in
/-- Invertibility belongs to the canonical support mate itself. -/
theorem fixedOrderedSupportMate_isIso :
    IsIso (fixedOrderedSupportMate C σ n b hb i M) := by
  rw [← fixedOrderedSupportMateIso_hom C σ n b hb hSmooth i M hM]
  infer_instance

end ArithCoh.Archimedean.ThetaFamily
