import LocalTemperedPathSection
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Compactness.Compact

/-!
# Actual rational point actions lift to the original graph cover

The original native Galois group is compact. Consequently its image under
any continuous homomorphism to the actual discrete graph quotient `ℤ` is
trivial. Applied to the CHECKED tempered path and original rational point
action, this constructs the graph-cover lift on every original cover.

This does not identify the graph cover with the original doubled cover.
In particular it does not manufacture `H`, a theta root torsor, or its
`Udd_j` marking. It removes the graph-kernel containment premise from the
actual point construction without assuming a theta evaluation identity.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.LocalSourceBindingGraphPoints

open CategoryTheory NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaResidueLocal ActualOriginalThetaResiduePaths
open ActualOriginalThetaResidueConstruction
open LocalTemperedNativePoint LocalTemperedPathSection

/-- Compactness and torsion-freeness, with no hypothesis on the image.
The subgroup is the actual image of `f`, not a finite replacement group. -/
theorem compact_to_graph_trivial {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (f : G →* Multiplicative ℤ) (hf : Continuous f) (g : G) :
    f g = 1 := by
  classical
  have hfinite : (f.range : Set (Multiplicative ℤ)).Finite :=
    (isCompact_range hf).finite_of_discrete
  letI : Finite f.range := hfinite.to_subtype
  have ht : IsOfFinOrder (⟨f g, g, rfl⟩ : f.range) := isOfFinOrder_of_finite _
  exact ((f.range.subtype).isOfFinOrder ht).eq_one'

variable (h27 : AffOrbicurve.CanLift27.{0})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)

local instance nativeCompact : CompactSpace (GK h27 D w) :=
  inferInstanceAs (CompactSpace
    (Iut.Frobenioid.PAdicGalois.GK (ActualNonarchPrimeStrip.prime D w)
      (ActualNonarchPrimeStrip.localField D w)))

/-- EVERY continuous native action on the original tempered group has zero
graph character. No cusp, graph-orientation, or theta-class substitution is
needed for this containment statement. -/
theorem native_action_graph_zero (C : GraphCharacter h27 D w)
    (s : GK h27 D w →* PiX h27 D w) (hs : Continuous s)
    (sigma : GK h27 D w) : C.character (s sigma) = 1 :=
  compact_to_graph_trivial (C.character.comp s)
    (C.continuous_character.comp hs) sigma

/-- Lift into the SAME original graph kernel; the underlying tempered
automorphism is unchanged on all objects and all arrows. -/
def graphLift (C : GraphCharacter h27 D w)
    (s : GK h27 D w →* PiX h27 D w) (hs : Continuous s) :
    GK h27 D w →* PiY h27 D w C where
  toFun sigma := ⟨s sigma, native_action_graph_zero h27 D w C s hs sigma⟩
  map_one' := Subtype.ext (map_one s)
  map_mul' sigma tau := Subtype.ext (map_mul s sigma tau)

theorem graphLift_continuous (C : GraphCharacter h27 D w)
    (s : GK h27 D w →* PiX h27 D w) (hs : Continuous s) :
    Continuous (graphLift h27 D w C s hs) := hs.subtype_mk _

theorem graphLift_inclusion (C : GraphCharacter h27 D w)
    (s : GK h27 D w →* PiX h27 D w) (hs : Continuous s) :
    C.character.ker.subtype.comp (graphLift h27 D w C s hs) = s := rfl

variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

/-- The constructed ORIGINAL residue and an actual tempered endpoint path
give a continuous action valued in the original graph cover, rather than
only in `PiX`. The path is not promoted from a finite-etale path. -/
def originalPointGraphAction (C : GraphCharacter h27 D w)
    (eta : EndpointPath h27 D w htwo hw z j) : GK h27 D w →* PiY h27 D w C :=
  graphLift h27 D w C
    ((temperedTransport h27 D w htwo hw z j eta).comp
      (originalPointAction h27 D w htwo hw z j))
    ((temperedTransport_continuous h27 D w htwo hw z j eta).comp
      (originalPointAction_continuous h27 D w htwo hw z j))

theorem originalPointGraphAction_continuous (C : GraphCharacter h27 D w)
    (eta : EndpointPath h27 D w htwo hw z j) :
    Continuous (originalPointGraphAction h27 D w htwo hw z j C eta) :=
  graphLift_continuous h27 D w C _ _

/-- On the original finite-etale covers this graph lift is exactly the
decomposition action for the induced actual point path. -/
theorem originalPointGraphAction_etale (C : GraphCharacter h27 D w)
    (eta : EndpointPath h27 D w htwo hw z j) (sigma : GK h27 D w) :
    tempToEtale h27 D w
      (originalPointGraphAction h27 D w htwo hw z j C eta sigma).1 =
    etaleDecomposition h27 D w htwo hw z j
      (originalPointResidue h27 D w htwo hw z j)
      (inducedEtalePath h27 D w htwo hw z j eta) sigma := by
  change tempToEtale h27 D w
    (temperedTransport h27 D w htwo hw z j eta
      (originalPointAction h27 D w htwo hw z j sigma)) = _
  rw [temperedTransport_comparison]
  rw [LocalTemperedPointComparison.originalPointComparison_action]
  rfl

end Iut.SourceFaithful.LocalSourceBindingGraphPoints

#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.compact_to_graph_trivial
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.native_action_graph_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.graphLift
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.graphLift_continuous
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.graphLift_inclusion
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.originalPointGraphAction
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.originalPointGraphAction_continuous
#print axioms Iut.SourceFaithful.LocalSourceBindingGraphPoints.originalPointGraphAction_etale
