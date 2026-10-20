import SourceFrobenioidStructurePoly

/-!
# cQ3: the actual prescribed PAIR of local-global collection categories

Source: IUT III Remark 3.9.5(ix), pp.141–142, (lc1)–(lc2), (lc-gl1)–(lc-gl3),
(fQ1)–(fQ2). The inputs here are Frobenioid presentations, their actual target
objects B_v, realification and localization functors. The first collection
category uses the source's structure-poly-morphism categories, the second uses
the underlying Frobenioids. Their comparison preserves localization and the
same global object. No ordinary set quotient or categorical universal property
is silently imposed on what the source describes as this pair.

The arithmetic input must still identify B_v with the prescribed weighted,
structure-sheaf-normalized det^{⊗M}(φ(P_B)), and construct the genuine local/global
Frobenioids, localizations, unit/Galois pullback actions, and descent input. This
file does not provide these arithmetic objects by anonymous surrogate data.
-/

universe w uV uD vD uL vL uG vG uR vR

namespace Iut.SourceFaithful.SourceFrobenioidFormalQuotient

open CategoryTheory
open Iut.Frobenioid
open Iut.SourceFaithful.SourceFrobenioidStructurePoly
open Iut.SourceFaithful.SourceLocalGlobalCollections

variable {V : Type uV}
variable {D : V → Type uD} [∀ v, Category.{vD} (D v)]
variable {Φ : ∀ v, DivMonoid.{w} (D v)}
variable {L : V → Type uL} [∀ v, Category.{vL} (L v)]
variable {G : Type uG} [Category.{vG} G]
variable {R : V → Type uR} [∀ v, Category.{vR} (R v)]
variable (P : ∀ v, L v ⥤ Elem (Φ v)) (B : ∀ v, L v)
variable (realify : ∀ v, L v ⥤ R v) (localize : ∀ v, G ⥤ R v)

/-- (fQ1): the FULL structure-orbit collection category, with the localization gluing. -/
abbrev DecoratedCollections :=
  Collection (fun v => Object.forget (P v) (B v) ⋙ realify v) localize

/-- (fQ2): the ordinary collection category over the SAME global/local Frobenioids. -/
abbrev OrdinaryCollections := Collection realify localize

/-- The comparison between the two categories in the source's formal-quotient pair. -/
def forgetDecoration :
    DecoratedCollections P B realify localize ⥤ OrdinaryCollections realify localize :=
  Collection.forgetLocalStructure (fun v => Object.forget (P v) (B v)) realify localize

instance : (forgetDecoration P B realify localize).Faithful := by
  unfold forgetDecoration
  infer_instance

/-- The whole global object survives unchanged, rather than only its numerical degree. -/
@[simp] theorem forgetDecoration_global
    (X : DecoratedCollections P B realify localize) :
    ((forgetDecoration P B realify localize).obj X).globalObj = X.globalObj := rfl

/-- Each ORIGINAL localization isomorphism survives literally. -/
@[simp] theorem forgetDecoration_localization
    (X : DecoratedCollections P B realify localize) (v : V) :
    (((forgetDecoration P B realify localize).obj X).localization v) =
      X.localization v := rfl

/-- All compatible collection automorphisms remain distinct in the comparison.
This does not assert that an unconstructed arithmetic Galois action is faithful. -/
theorem forgetDecoration_aut_injective
    (X : DecoratedCollections P B realify localize) :
    Function.Injective ((forgetDecoration P B realify localize).mapIso : (X ≅ X) → _) :=
  Collection.forgetLocalStructure_aut_injective
    (fun v => Object.forget (P v) (B v)) X

end Iut.SourceFaithful.SourceFrobenioidFormalQuotient
