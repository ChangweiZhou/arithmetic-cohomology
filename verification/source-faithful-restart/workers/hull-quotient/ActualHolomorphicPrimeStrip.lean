import Iut.Anabelian.GenuineEtale
import SourceCategoryIsomorphismClasses
import SourceFrobenioidOrbitBase
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Original holomorphic finite-place D components on GENUINE fundamental groups

IUT I Definition4.1(i),(ii), pp95-96; §0p35. At bad places use connected
TEMPERED coverings of the original local X-underlined, not its core or a
field group; at good finite places use connected finite etale coverings of
that same original local curve. The actual native groups here are the
existing function-field/unramified etale group and actual integral-model
fiber-automorphism tempered group, via genuineEtaleData/temperedTheory.

The source B^temp connected cover category keeps every open subgroup whose
actual quotient cover is countable, and ALL equivariant cover arrows. The
isomorph category keeps ALL natural-iso classes of category equivalences.
No reconstruction or theta Kummer class is asserted by these definitions.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualHolomorphicPrimeStrip

open NumberField CategoryTheory Iut.Frobenioid
open Iut.Anabelian

section CountableCovers
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- Literal connected B^temp objects, with actual countable quotient covering sets. -/
def countableProperty : ObjectProperty (OrbitObj G) := fun A => Countable (G ⧸ A.H)

/-- The FULL connected countable continuous-cover category of the actual group. -/
abbrev CountableCovers := (countableProperty G).FullSubcategory

/-- No actual equivariant arrow is omitted by the source countability condition. -/
def countableForget : CountableCovers G ⥤ OrbitObj G := (countableProperty G).ι

instance countableForget_full : (countableForget G).Full := by
  dsimp only [countableForget]
  infer_instance
instance countableForget_faithful : (countableForget G).Faithful := by
  dsimp only [countableForget]
  infer_instance
end CountableCovers

variable (h27 : AffOrbicurve.CanLift27.{u})

/-- The existing genuine arithmetic geometry, with only the exact CanLift27 upstream input. -/
abbrev genuineAG := modelAG (genuinePi1Theory h27)

/-- The existing actual integral-model tempered theory over the SAME genuine etale theory. -/
abbrev genuineTG := modelTG (genuinePi1Theory h27) (temperedTheory (genuineEtaleData h27))

variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))

abbrev ModField := ↥(Iut.fieldOfModuli D.F D.E)
abbrev Index := FinitePlace (ModField h27 D)

/-- The ORIGINAL X-underlined localized at the actual section place; the core is not substituted. -/
def localCurve (w : Index h27 D) : Orbicurve (Iut.localCompletion (D.V.sectFin w)) :=
  Iut.localize (D.V.sectFin w) D.orb.XKu

/-- True arithmetic etale pi1 of that actual local orbicurve. -/
abbrev etaleGroup (w : Index h27 D) := (localCurve h27 D w).genuinePi1

/-- True tempered pi1 from its genuine integral-model covering fiber functor. -/
abbrev temperedGroup (w : Index h27 D) :=
  (localCurve h27 D w).temperedPresentation.1.canonicalTemperedPi1

/-- The source bad-place holomorphic connected-temperoid component. -/
def badCategory (w : Index h27 D) : Cat.{u,u} :=
  Cat.of (CountableCovers (temperedGroup h27 D w))

/-- The source good-place holomorphic connected Galois-cover component. -/
def goodCategory (w : Index h27 D) : Cat.{u,u} :=
  Cat.of (OrbitObj (etaleGroup h27 D w))

/-- Original finite-place holomorphic D component with the exact bad/good convention. -/
def nativeCategory (w : Index h27 D) : Cat.{u,u} := by
  classical
  exact if w ∈ D.VBad then badCategory h27 D w else goodCategory h27 D w

/-- The source isomorph condition, on actual native holomorphic arithmetic categories. -/
structure Strip where
  component : Index h27 D → Cat.{u,u}
  isNative : ∀ w, Nonempty (component w ≌ nativeCategory h27 D w)

/-- ALL category equivalence classes, retaining the source's full automorphism ambiguity. -/
abbrev Hom (S T : Strip h27 D) := ∀ w,
  SourceCategoryIsomorphismClasses.IsoClass (S.component w) (T.component w)

/-- The original full arithmetic isomorphism groupoid, with every component class retained. -/
instance stripGroupoid : Groupoid (Strip h27 D) where
  Hom := Hom h27 D
  id S w := SourceCategoryIsomorphismClasses.identity (S.component w)
  comp f g w := SourceCategoryIsomorphismClasses.compose (f w) (g w)
  id_comp f := by funext w; exact SourceCategoryIsomorphismClasses.identity_compose (f w)
  comp_id f := by funext w; exact SourceCategoryIsomorphismClasses.compose_identity (f w)
  assoc f g h := by funext w; exact SourceCategoryIsomorphismClasses.compose_assoc (f w) (g w) (h w)
  inv f w := SourceCategoryIsomorphismClasses.inverse (f w)
  inv_comp f := by funext w; exact SourceCategoryIsomorphismClasses.inverse_compose (f w)
  comp_inv f := by funext w; exact SourceCategoryIsomorphismClasses.compose_inverse (f w)

/-- The actual native finite-place holomorphic prime-strip. -/
def native : Strip h27 D :=
  ⟨nativeCategory h27 D,fun _ => ⟨CategoryTheory.Equivalence.refl⟩⟩

/-- Arbitrary genuine equivalences give source maps; no field-automorphism restriction. -/
def fromEquivalences {S T : Strip h27 D}
    (e : ∀ w, S.component w ≌ T.component w) : Hom h27 D S T :=
  fun w => SourceCategoryIsomorphismClasses.ofEquivalence _ _ (e w)

end Iut.SourceFaithful.ActualHolomorphicPrimeStrip

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.countableProperty
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.CountableCovers
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.countableForget
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.countableForget_full
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.countableForget_faithful
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.genuineAG
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.genuineTG
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.ModField
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.Index
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.localCurve
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.etaleGroup
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.temperedGroup
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.badCategory
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.goodCategory
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.nativeCategory
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.Strip
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.Hom
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.stripGroupoid
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.native
#print axioms Iut.SourceFaithful.ActualHolomorphicPrimeStrip.fromEquivalences
