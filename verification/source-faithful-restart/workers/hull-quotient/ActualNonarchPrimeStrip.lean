import SourceCategoryIsomorphismClasses
import ActualLocalFieldRealization
import Iut.Cor312.ThetaData.Basic
import Iut.Cor312.ThetaData.PlaceUnder
import Iut.Concrete.LocalConstruct.Arithmetic

/-!
# The actual nonarchimedean monoanalytic D-prime-strip and its FULL isomorphism groupoid

IUT I Definition4.1(iii),(iv), pp96; Examples3.2(i),3.3(i); §0pp33,35.
At the actual chosen place v=D.V.sectFin(w), D^>_v is the connected Galois
category B(G_Kv)^0. Here it is its true full open-subgroup orbit category,
for the absolute Galois group of the ORIGINAL selected completion.
Isomorphs are categories equivalent to that category, and morphisms in this
FULL ISOMORPHISM GROUPOID are all natural-iso classes of equivalences.
There is no restriction to field automorphisms or chosen fiber functors.

This is the finite-place part of the original D^> prime-strip, the kind
appearing in III3.11. The archimedean TM^> part and the holomorphic
(tempered/etale) D-prime-strip remain separate constructions.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualNonarchPrimeStrip

open NumberField CategoryTheory Iut.LocalConstruct Iut.Frobenioid
open ActualLocalFieldRealization
namespace Coarse
export SourceCategoryIsomorphismClasses (IsoClass ofEquivalence compose identity inverse)
end Coarse

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

abbrev ModField := ↥(Iut.fieldOfModuli D.F D.E)
abbrev Index := FinitePlace (ModField D)

/-- The genuine rational residue prime of the selected completion. -/
def prime (w : Index D) : Nat.Primes :=
  ⟨residueChar (D.V.sectFin w), residueChar_prime (D.V.sectFin w)⟩

instance primeFact (w : Index D) :
    Fact (residueChar (D.V.sectFin w) = prime D w) := ⟨rfl⟩

/-- This prime agrees with the original Fmod-place, by the actual lies-over relation. -/
theorem prime_eq_base (w : Index D) : (prime D w : ℕ) = residueChar w :=
  Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w)

/-- The actual local field, with its original completion embedding retained upstream. -/
def localField (w : Index D) : IntermediateField ℚ_[prime D w] (PadicAlgCl (prime D w)) :=
  completionImage (prime D w) (D.V.sectFin w)

/-- Actual connected finite Galois-cover category, retaining EVERY open subgroup and arrow. -/
def nativeCategory (w : Index D) : Cat.{0,0} :=
  Cat.of (OrbitObj (PAdicGalois.GK (prime D w) (localField D w)))

/-- Exactly the source isomorph condition, for actual arithmetic components. -/
structure Strip where
  localCategory : Index D → Cat.{0,0}
  isNative : ∀ w, Nonempty (localCategory w ≌ nativeCategory D w)

/-- Original native arithmetic prime-strip (finite-place part). -/
def native : Strip D :=
  ⟨nativeCategory D, fun _ => ⟨CategoryTheory.Equivalence.refl⟩⟩

/-- All source local equivalence classes, independently at EVERY original place. -/
abbrev Hom (S T : Strip D) := ∀ w, Coarse.IsoClass (S.localCategory w) (T.localCategory w)

instance stripGroupoid : Groupoid (Strip D) where
  Hom := Hom D
  id S w := Coarse.identity (S.localCategory w)
  comp f g w := Coarse.compose (f w) (g w)
  id_comp f := by funext w; exact SourceCategoryIsomorphismClasses.identity_compose (f w)
  comp_id f := by funext w; exact SourceCategoryIsomorphismClasses.compose_identity (f w)
  assoc f g h := by funext w; exact SourceCategoryIsomorphismClasses.compose_assoc (f w) (g w) (h w)
  inv f w := Coarse.inverse (f w)
  inv_comp f := by funext w; exact SourceCategoryIsomorphismClasses.inverse_compose (f w)
  comp_inv f := by funext w; exact SourceCategoryIsomorphismClasses.compose_inverse (f w)

/-- Every such source isomorph has an isomorphism to the actual arithmetic native strip. -/
def toNative (S : Strip D) : S ≅ native D :=
  { hom := fun w => Coarse.ofEquivalence _ _ (S.isNative w).some
    inv := fun w => Coarse.ofEquivalence _ _ (S.isNative w).some.symm
    hom_inv_id := by funext w; exact Quotient.sound ⟨(S.isNative w).some.unitIso.symm⟩
    inv_hom_id := by funext w; exact Quotient.sound ⟨(S.isNative w).some.counitIso⟩ }

/-- The actual source isomorphism set is never restricted to scalar/field maps. -/
def fromEquivalences {S T : Strip D}
    (e : ∀ w, S.localCategory w ≌ T.localCategory w) : S ⟶ T :=
  fun w => Coarse.ofEquivalence _ _ (e w)

/-- Literal source equality: every component is identified exactly up to natural isomorphism. -/
theorem fromEquivalences_eq_iff {S T : Strip D}
    (e f : ∀ w, S.localCategory w ≌ T.localCategory w) :
    fromEquivalences D e = fromEquivalences D f ↔
      ∀ w, Nonempty ((e w).functor ≅ (f w).functor) := by
  constructor
  · intro h w
    exact (SourceCategoryIsomorphismClasses.ofEquivalence_eq_iff _ _).mp (congrFun h w)
  · intro h
    funext w
    exact (SourceCategoryIsomorphismClasses.ofEquivalence_eq_iff _ _).mpr (h w)

/-- Every full prime-strip isomorphism has actual equivalence representatives, without fixing them. -/
theorem all_morphisms_represented {S T : Strip D} (f : S ⟶ T) :
    ∃ e : ∀ w, S.localCategory w ≌ T.localCategory w, fromEquivalences D e = f := by
  refine ⟨fun w => Quotient.out (f w), ?_⟩
  funext w
  exact Quotient.out_eq (f w)

end Iut.SourceFaithful.ActualNonarchPrimeStrip

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.ModField
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.Index
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.prime
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.primeFact
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.prime_eq_base
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.localField
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.nativeCategory
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.Strip
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.native
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.Hom
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.stripGroupoid
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.toNative
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.fromEquivalences
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.fromEquivalences_eq_iff
#print axioms Iut.SourceFaithful.ActualNonarchPrimeStrip.all_morphisms_represented
