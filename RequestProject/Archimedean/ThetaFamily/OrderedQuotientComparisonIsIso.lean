import RequestProject.Archimedean.ThetaFamily.OrderedQuotientComparisonMap
import RequestProject.Archimedean.ThetaFamily.FixedOrderedFiltrationSpecialization
import RequestProject.Archimedean.ThetaFamily.FixedOrderedFamilyComparison
import RequestProject.Archimedean.OrderedFamily.PointFiltrationExactness
import RequestProject.SheafCohomology.AbelianSheafExt
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Invertibility of the canonical ordered-quotient comparison

SOURCE ONLY, UNCOMPILED, NOT ACCEPTED. Pending prerequisite sources are
identified separately from the accepted862 context in the accompanying pins.

The induction keeps ONE fixed original parameter scheme, total space,
projection, actual complex point, and whole-curve fibre map. Its rows are
the literal original cokernel filtration, first pushed and pulled, and
first pulled and pushed. Its three components are the SAME canonical mate.

The top row is exact by the constructed local splitting at the actual
point. The bottom row is exact by the inclusion- and projection-normalized
specialization of BOTH original arrows, followed by the actual supported
point-filtration theorem. No general exactness of pushforward or pullback
is used. The induction includes empty lists and arbitrary repeated indices.
No ambient H1 vanishing, finite cohomology, determinant, theta, or metric
comparison is asserted or assumed.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OrderedFamily

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (n : ℕ)
  (b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left)
  (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)

local notation "π" => orderedProjection C σ n
local notation "j" => orderedFibreMap C σ n b hb
local notation "f" => complexFibreMap C σ

/-- Named actual-site foundations, with no finite-cohomology premise. -/
local instance orderedComparisonIsoHasExtTotal :
    HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (orderedTotal C σ n)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (orderedTotal C σ n))

local instance orderedComparisonIsoHasExtBase :
    HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (orderedParameters C σ n).left) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (orderedParameters C σ n).left)

local instance orderedComparisonIsoInjectivesBase :
    EnoughInjectives (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (orderedParameters C σ n).left) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives
    (TopCat.of (orderedParameters C σ n).left)

local instance orderedComparisonIsoHasExtCurve :
    HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (complexFibre C σ))

local instance orderedComparisonIsoHasExtPoint :
    HasExt.{0} (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt (TopCat.of (Spec (CommRingCat.of ℂ)))

local instance orderedComparisonIsoInjectivesPoint :
    EnoughInjectives (CategoryTheory.Sheaf
      (Opens.grothendieckTopology (Spec (CommRingCat.of ℂ))) AddCommGrpCat.{0}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives
    (TopCat.of (Spec (CommRingCat.of ℂ)))

/-- Properness of the literal projection is base change of the actual curve. -/
local instance orderedComparisonIsoProperProjection : IsProper π := by
  letI orderedComparisonIsoProperBaseChange :
      MorphismProperty.IsStableUnderBaseChange (@IsProper) :=
    IsProper.isStableUnderBaseChange
  exact MorphismProperty.pullback_snd f (orderedParameters C σ n).hom
    (complexFibreMap_isProper C σ)

/-- Zero preservation comes from the actual adjunctions, not an exactness
assumption. These names are local to this receiver's instance search. -/
local instance orderedComparisonIsoPushforwardProjectionZero :
    (Scheme.Modules.pushforward π).PreservesZeroMorphisms := by
  letI orderedComparisonIsoProjectionRightAdjoint :
      (Scheme.Modules.pushforward π).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction π).isRightAdjoint
  exact Functor.preservesZeroMorphisms_of_isRightAdjoint _

local instance orderedComparisonIsoPullbackPointZero :
    (Scheme.Modules.pullback b).PreservesZeroMorphisms := by
  letI orderedComparisonIsoPointLeftAdjoint :
      (Scheme.Modules.pullback b).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction b).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint _

local instance orderedComparisonIsoPullbackFibreZero :
    (Scheme.Modules.pullback j).PreservesZeroMorphisms := by
  letI orderedComparisonIsoFibreLeftAdjoint :
      (Scheme.Modules.pullback j).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction j).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_isLeftAdjoint _

local instance orderedComparisonIsoPushforwardCurveZero :
    (Scheme.Modules.pushforward f).PreservesZeroMorphisms := by
  letI orderedComparisonIsoCurveRightAdjoint :
      (Scheme.Modules.pushforward f).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact Functor.preservesZeroMorphisms_of_isRightAdjoint _

/-- The original filtration morphism has the literal canonical comparison
as every component. Naturality supplies both original-arrow squares. -/
def fixedOrderedComparisonFiltration
    (A : (orderedTotal C σ n).Modules) (i : Fin n) (ii : List (Fin n)) :
    let M := iteratedKernel π A (fixedOrderedGraphSections C σ n ii)
    let u := (insertionSequence (fixedOrderedGraphSection C σ n i).val M).f
    let v := iteratedInclusion π A (fixedOrderedGraphSections C σ n ii)
    ((cokernelFiltration u v).map (Scheme.Modules.pushforward π)).map
        (Scheme.Modules.pullback b) ⟶
      ((cokernelFiltration u v).map (Scheme.Modules.pullback j)).map
        (Scheme.Modules.pushforward f) :=
  (cokernelFiltration
      (insertionSequence (fixedOrderedGraphSection C σ n i).val
        (iteratedKernel π A (fixedOrderedGraphSections C σ n ii))).f
      (iteratedInclusion π A (fixedOrderedGraphSections C σ n ii))).mapNatTrans
    (orderedModuleComparison C σ n b hb)

/-- The target row is exact because it is isomorphic, including BOTH maps,
to the actual pushed point-insertion filtration. Pushforward is never
assumed exact on arbitrary short complexes. -/
theorem fixedOrderedTargetFiltration_shortExact
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (i : Fin n) (ii : List (Fin n)) :
    let M := iteratedKernel π A (fixedOrderedGraphSections C σ n ii)
    let u := (insertionSequence (fixedOrderedGraphSection C σ n i).val M).f
    let v := iteratedInclusion π A (fixedOrderedGraphSections C σ n ii)
    (((cokernelFiltration u v).map (Scheme.Modules.pullback j)).map
      (Scheme.Modules.pushforward f)).ShortExact := by
  letI orderedComparisonIsoTargetProperCurve : IsProper f := complexFibreMap_isProper C σ
  letI orderedComparisonIsoTargetSmoothCurve : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  let F := Scheme.Modules.pullback j
  let N := iteratedKernel f (F.obj A) (fixedOrderedPointSections C σ n b hb ii)
  let q := orderedFibrePoint C σ n b hb i
  let v := iteratedInclusion f (F.obj A) (fixedOrderedPointSections C σ n b hb ii)
  have hN : LocallyRankOne N :=
    iteratedKernel_locallyRankOne f (F.obj A)
      (pullback_locallyRankOne j A hA) (fixedOrderedPointSections C σ n b hb ii)
  have hPoint : (pushforwardInsertionFiltration f q.val v).ShortExact :=
    pushforwardInsertionFiltration_shortExact f q.val q.property hN v
  let e := (Scheme.Modules.pushforward f).mapShortComplex.mapIso
    (fixedOrderedCokernelFiltrationIso C σ n b hb hSmooth A hA i ii)
  exact ShortComplex.shortExact_of_iso e.symm hPoint

/-- Finite insertion induction proves invertibility of the SAME canonical
mate on the actual iterated cokernel, for every list in the fixed family. -/
theorem fixedOrderedIteratedComparison_isIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (A : (orderedTotal C σ n).Modules) (hA : LocallyRankOne A)
    (ii : List (Fin n)) :
    IsIso ((orderedModuleComparison C σ n b hb).app
      (cokernel (iteratedInclusion π A (fixedOrderedGraphSections C σ n ii)))) := by
  letI orderedComparisonIsoInductionProperCurve : IsProper f := complexFibreMap_isProper C σ
  letI orderedComparisonIsoInductionSmoothCurve : SmoothOfRelativeDimension 1 f :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI orderedComparisonIsoSmoothBaseChange :
      MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI orderedComparisonIsoInductionSmoothProjection : SmoothOfRelativeDimension 1 π :=
    MorphismProperty.pullback_snd _ _ (inferInstance : SmoothOfRelativeDimension 1 f)
  induction ii with
  | nil =>
      change IsIso ((orderedModuleComparison C σ n b hb).app (cokernel (𝟙 A)))
      have hz : IsZero (cokernel (𝟙 A)) := isZero_cokernel_of_epi (𝟙 A)
      let P := Scheme.Modules.pushforward π ⋙ Scheme.Modules.pullback b
      let R := Scheme.Modules.pullback j ⋙ Scheme.Modules.pushforward f
      exact isIso_of_source_target_iso_zero _
        (P.map_isZero hz).isoZero (R.map_isZero hz).isoZero
  | cons i ii ih =>
      let s := fixedOrderedGraphSection C σ n i
      let ss := fixedOrderedGraphSections C σ n ii
      let M := iteratedKernel π A ss
      let φ := fixedOrderedComparisonFiltration C σ n b hb A i ii
      have hM : LocallyRankOne M := iteratedKernel_locallyRankOne π A hA ss
      have hTop :=
        iterated_pushforward_filtration_point_shortExact π A hA s ss b
      have hBottom :=
        fixedOrderedTargetFiltration_shortExact C σ n b hb hSmooth A hA i ii
      letI orderedComparisonIsoLeft : IsIso φ.τ₁ := by
        change IsIso ((orderedModuleComparison C σ n b hb).app
          (cokernel (insertionSequence s.val M).f))
        exact fixedOrderedFamilyComparison_isIso C σ n b hb hSmooth i M hM
      letI orderedComparisonIsoRight : IsIso φ.τ₃ := ih
      exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hTop hBottom

/-- The accepted full ordered quotient specializes by its ORIGINAL
comparison map. The all-indices equality and actual coefficient-line
pullback discharge the arbitrary-list endpoint without new assumptions. -/
theorem orderedQuotientComparisonMap_isIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    IsIso (orderedQuotientComparisonMap C σ n b hb E) := by
  have hA : LocallyRankOne (orderedCoefficient C σ n E) :=
    pullback_locallyRankOne _ E hE
  have h := fixedOrderedIteratedComparison_isIso C σ n b hb hSmooth
    (orderedCoefficient C σ n E) hA (List.ofFn (fun i : Fin n => i))
  change IsIso ((orderedModuleComparison C σ n b hb).app
    (cokernel (iteratedInclusion π (orderedCoefficient C σ n E)
      (orderedSections C σ n))))
  exact Eq.mp (congrArg
    (fun ss : List (FamilySection π) =>
      IsIso ((orderedModuleComparison C σ n b hb).app
        (cokernel (iteratedInclusion π (orderedCoefficient C σ n E) ss))))
    (fixedOrderedGraphSections_all C σ n)) h

/-- Packaging only the proved invertibility of the existing canonical map.
The target is still the actual pulled original cokernel on the whole curve. -/
def orderedQuotientComparisonIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    (Scheme.Modules.pullback b).obj (orderedQuotient C σ n E) ≅
      (Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback j).obj (orderedTotalInsertionQuotient C σ n E)) := by
  letI orderedComparisonIsoOriginal :=
    orderedQuotientComparisonMap_isIso C σ n b hb hSmooth E hE
  exact asIso (orderedQuotientComparisonMap C σ n b hb E)

/-- The resulting isomorphism has precisely the original comparison as hom. -/
theorem orderedQuotientComparisonIso_hom
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E) :
    (orderedQuotientComparisonIso C σ n b hb hSmooth E hE).hom =
      orderedQuotientComparisonMap C σ n b hb E := rfl

end ArithCoh.Archimedean.ThetaFamily
