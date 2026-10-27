import GateACanonicalActionNode
/-! Source draft. The actual completed-node action in its literal Gamma
coordinates; this is the coefficient naturality input for weighted sheaf gluing.
No source action or gluing identity is supplied as a premise. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionNodeSections
open GateACanonicalActionNode
variable {R S : Type u} [CommRing R] [CommRing S]
  [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (J : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ J)
  (qR : R) (qS a b : S) (hq : φ qR=(a*b)*qS)
local instance sourceAdic : IsAdicRing (annulusIdealOfDefinition R I qR) :=
  annulus_isAdicRing R I qR I.fg_of_isNoetherianRing
local instance targetAdic : IsAdicRing (annulusIdealOfDefinition S J qS) :=
  annulus_isAdicRing S J qS J.fg_of_isNoetherianRing

/-- This identifies the SAME formal-node morphism's Gamma map, not an
independently chosen map of coordinate rings. -/
theorem formalNodeMap_sections :
    globalSectionsMap (annulusIdealOfDefinition R I qR) (annulusIdealOfDefinition S J qS)
      (formalNodeMap I J φ hφ qR qS a b hq) = nodeMap I J φ hφ qR qS a b hq := by
  unfold formalNodeMap
  exact globalSectionsMap_locallyRingedSpaceMap _ _ _ _

/-- Literal coefficient naturality before specialization to original fields. -/
theorem formalNodeMap_sections_constant (c : R) :
    globalSectionsMap (annulusIdealOfDefinition R I qR) (annulusIdealOfDefinition S J qS)
      (formalNodeMap I J φ hφ qR qS a b hq)
      (algebraMap R (annulusAlgebra R I qR) c) =
        algebraMap S (annulusAlgebra S J qS) (φ c) := by
  rw [formalNodeMap_sections]
  exact nodeMap_constant I J φ hφ qR qS a b hq c
/-- The literal node x coordinate, needed for the original T² transition. -/
theorem formalNodeMap_sections_x :
    globalSectionsMap (annulusIdealOfDefinition R I qR) (annulusIdealOfDefinition S J qS)
      (formalNodeMap I J φ hφ qR qS a b hq) (overlapX R I qR) =
      algebraMap S (annulusAlgebra S J qS) a * overlapX S J qS := by
  rw [formalNodeMap_sections]
  exact nodeMap_x I J φ hφ qR qS a b hq

section BasicOpenSquare
variable {A : Type u} [CommRing A] [TopologicalSpace A]
    (J₀ : Ideal A) [IsAdicRing J₀] (x : A)
    [IsAdicRing (awayCompletionIdeal J₀ x)]
    (f : locallyRingedSpaceObj J₀ ⟶ locallyRingedSpaceObj J₀)
    (g : locallyRingedSpaceObj (awayCompletionIdeal J₀ x) ⟶
      locallyRingedSpaceObj (awayCompletionIdeal J₀ x))
    (hs : g ≫ basicOpenChart J₀ x = basicOpenChart J₀ x ≫ f)
include hs in
/-- A derived geometric overlap square gives the exact ring restriction
square. In the original consumer hs is overlapAction_node_square, not a
supplied source-action compatibility. -/
theorem basicOpen_sections_square :
    (globalSectionsMap (awayCompletionIdeal J₀ x) (awayCompletionIdeal J₀ x) g).comp
      (awayCompletionHom J₀ x) =
    (awayCompletionHom J₀ x).comp (globalSectionsMap J₀ J₀ f) := by
  have h := congrArg (globalSectionsMap J₀ (awayCompletionIdeal J₀ x)) hs
  simpa only [globalSectionsMap_comp, globalSectionsMap_basicOpenChart] using h
end BasicOpenSquare
end Iut.SourceFaithful.GateACanonicalActionNodeSections
#print axioms Iut.SourceFaithful.GateACanonicalActionNodeSections.formalNodeMap_sections
#print axioms Iut.SourceFaithful.GateACanonicalActionNodeSections.formalNodeMap_sections_constant

#print axioms Iut.SourceFaithful.GateACanonicalActionNodeSections.basicOpen_sections_square

#print axioms Iut.SourceFaithful.GateACanonicalActionNodeSections.formalNodeMap_sections_x
