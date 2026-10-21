import GateBOriginalInertia
import ActualOriginalAllLogDiagramVerticesKappa

/-! B2's rational/coric group arrow, using the SAME original restriction.
This is distinct from ordinary CorePi1 localization. The earlier genuine
coarse-coordinate input remains explicit; no total product closure or full
local-corics classification is claimed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalKappaSolLocalization
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers ActualOriginalAllLogDiagramVerticesCoric
open ActualOriginalAllLogDiagramVerticesKappa LocalSourceAssemblyOriginalFunctionClosure
open LocalGateBCoreRestriction
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27

/-- The actual rational restriction followed by the EXACT existing κ-sol
intersection quotient. This is not an ordinary-CorePi1 factorization. -/
def nativeKappaSolLocalization : CurveGalois h27 D w →* KappaSol h27 D S c :=
  (kappaQuotient h27 D S c).comp (rationalRestrictionHom h27 D S w)

/-- ALL original coric root choices keep their values and native Galois action. -/
theorem coric_action_value (σ : CurveGalois h27 D w) (x : CoricRoots h27 D S c) :
    sourceClosureValue h27 D S w
      (kappaCoricAction h27 D S c (nativeKappaSolLocalization h27 D S c w σ) x).val =
      σ.val (sourceClosureValue h27 D S w x.val) := by
  change sourceClosureValue h27 D S w
    (rationalRestriction h27 D S w σ x.val) = _
  exact rationalRestriction_value h27 D S w σ x.val

/-- The SAME restriction also retains EVERY solvable constant, not only roots. -/
theorem solvable_action_value (σ : CurveGalois h27 D w) (x : solvableConstants h27 D S) :
    sourceClosureValue h27 D S w
      (kappaSolvableAction h27 D S c (nativeKappaSolLocalization h27 D S c w σ) x).val =
      σ.val (sourceClosureValue h27 D S w x.val) := by
  change sourceClosureValue h27 D S w
    (rationalRestriction h27 D S w σ x.val) = _
  exact rationalRestriction_value h27 D S w σ x.val

/-- Every actual κ-solvable function (solvable constant times coric root) uses
that SAME arrow, with no extra per-function localization or action premise. -/
theorem kappa_function_action_value (σ : CurveGalois h27 D w)
    (x : SolvableCoricFunctions h27 D S c) :
    sourceClosureValue h27 D S w
      (kappaFunctionsAction h27 D S c (nativeKappaSolLocalization h27 D S c w σ) x).val =
      σ.val (sourceClosureValue h27 D S w x.val) := by
  change sourceClosureValue h27 D S w
    (rationalRestriction h27 D S w σ x.val) = _
  exact rationalRestriction_value h27 D S w σ x.val

/-- Exactly the source partial product, without declaring all pairs composable. -/
theorem localized_coric_product {x y z : CoricRoots h27 D S c}
    (h : coricProduct h27 D S c x y z) :
    sourceClosureValue h27 D S w x.val * sourceClosureValue h27 D S w y.val =
      sourceClosureValue h27 D S w z.val := by
  rw [← map_mul, h]

/-- The κ-sol kernel simultaneously remembers ALL roots and ALL solvable
constants, measured in the actual original local function closure. -/
theorem nativeKappaSol_kernel_iff (σ : CurveGalois h27 D w) :
    nativeKappaSolLocalization h27 D S c w σ = 1 ↔
      (∀ x : CoricRoots h27 D S c,
        σ.val (sourceClosureValue h27 D S w x.val) = sourceClosureValue h27 D S w x.val) ∧
      (∀ a : solvableConstants h27 D S,
        σ.val (sourceClosureValue h27 D S w a.val) = sourceClosureValue h27 D S w a.val) := by
  change kappaQuotient h27 D S c (rationalRestriction h27 D S w σ) = 1 ↔ _
  have hq : kappaQuotient h27 D S c (rationalRestriction h27 D S w σ) = 1 ↔
      rationalRestriction h27 D S w σ ∈ kappaSolKernel h27 D S c :=
    QuotientGroup.eq_one_iff (rationalRestriction h27 D S w σ)
  rw [hq]
  change rationalRestriction h27 D S w σ ∈ coricKernel h27 D S c ⊓ solvableKernel h27 D S ↔ _
  rw [Subgroup.mem_inf, coricKernel_iff, solvableKernel_iff]
  have hv (a : Closure h27 D S) :
      rationalRestriction h27 D S w σ a = a ↔
        σ.val (sourceClosureValue h27 D S w a) = sourceClosureValue h27 D S w a := by
    constructor
    · intro ha
      have h := rationalRestriction_value h27 D S w σ a
      rwa [ha, eq_comm] at h
    · intro ha
      apply (sourceClosureValue h27 D S w).injective
      rw [rationalRestriction_value]
      exact ha
  simp only [hv]

end Iut.SourceFaithful.GateBOriginalKappaSolLocalization
#print axioms Iut.SourceFaithful.GateBOriginalKappaSolLocalization.coric_action_value
#print axioms Iut.SourceFaithful.GateBOriginalKappaSolLocalization.kappa_function_action_value
#print axioms Iut.SourceFaithful.GateBOriginalKappaSolLocalization.nativeKappaSol_kernel_iff
