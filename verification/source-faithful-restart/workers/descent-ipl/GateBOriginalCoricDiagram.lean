import GateBRationalRestrictionTopology
import GateBLocalCoricRoots

/-! B2 endpoint relative only to the exact SAME-core earlier coarse-coordinate
input (IUT I Remark 3.1.7). All localization/action/product/root facts below are
constructed. This does not close the horizontal poly source strip or all-log
diagram, and does not turn arbitrary coric radicals into unramified covers. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
universe u
namespace Iut.SourceFaithful.GateBOriginalCoricDiagram
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric ActualOriginalAllLogDiagramVerticesKappa
open LocalSourceAssemblyOriginalFunctionClosure GateBLocalCoricPredicate
open GateBLocalRationalCoricAction GateBFullKappaSolLocalization
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27

/-- Original κ-sol/local coric arrow, continuous, equivariant and retaining the
source partial products and every positive native root choice. -/
theorem original_coric_diagram :
    Continuous (nativeKappaSolLocalization h27 D S c w) ∧
    (∀ (σ : NativeRationalGalois h27 D w) (x : CoricRoots h27 D S c),
      coricLocalization h27 D S c w
        (kappaCoricAction h27 D S c (nativeKappaSolLocalization h27 D S c w σ) x) =
      localCoricAction h27 D S c w σ (coricLocalization h27 D S c w x)) ∧
    (∀ (x y z : CoricRoots h27 D S c), coricProduct h27 D S c x y z →
      localCoricProduct h27 D S c w (coricLocalization h27 D S c w x)
        (coricLocalization h27 D S c w y) (coricLocalization h27 D S c w z)) ∧
    (∀ (x : LocalCoricRoots h27 D S c w) (n : ℕ), 0 < n →
      ∃ y : LocalCoricRoots h27 D S c w, y.val ^ n = x.val) ∧
    (∀ x : FunctionClosure h27 D w, IsOfFinOrder x → LocalInfinityCoric h27 D S c w x) := by
  refine ⟨GateBRationalRestrictionTopology.kappaSolLocalization_continuous h27 D S w c,
    coricLocalization_equivariant h27 D S c w, ?_, ?_, ?_⟩
  · intro x y z h
    exact coricLocalization_product h27 D S c w h
  · intro x n hn
    exact GateBLocalCoricRoots.exists_root h27 D S c w x hn
  · intro x hx
    exact GateBLocalCoricRoots.torsion_local h27 D S c w hx

end Iut.SourceFaithful.GateBOriginalCoricDiagram
#print axioms Iut.SourceFaithful.GateBOriginalCoricDiagram.original_coric_diagram
