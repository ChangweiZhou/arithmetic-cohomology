import SourceFrobenioidStructurePoly

/-!
# The pullback action mechanism used in cQ3

IUT III Remark 3.9.5(ix), cQ3 invokes actual Frobenioid pullback morphisms
(FrdI Definitions 1.2(ii), 1.3(i)(c)). The universal property constructs,
rather than assumes, the unique lift of compatible automorphisms of a cover's
base and target. The entire structure-poly orbit is retained.

The local Galois identification still requires the actual IUT base categories
and geometric covers. The local unit group here is the source's literal
Ounits (base-identity linear automorphisms), not an anonymous replacement group.
-/

universe w v u v' u'

namespace Iut.SourceFaithful.SourceFrobenioidPullbackActions

open CategoryTheory
open Iut.Frobenioid
open Iut.SourceFaithful.SourceFrobenioidStructurePoly

variable {D : Type u} [Category.{v} D] {Φ : DivMonoid.{w} D}
variable {C : Type u'} [Category.{v'} C] {P : C ⥤ Elem Φ}
variable {X Y B : C} (p : X ⟶ B) (hp : IsPullback P p)

/-- The actual Frobenioid pullback universal property separates its lifts. -/
theorem pullback_ext (hp : IsPullback P p) {Z : C} (f g : Z ⟶ X)
    (h : f ≫ p = g ≫ p) (hb : Base P f = Base P g) : f = g := by
  exact (hp Z (g ≫ p) (Base P g) (Base_comp g p).symm).unique ⟨h, hb⟩ ⟨rfl, rfl⟩

/-- Compatible target/base automorphisms, exactly the input to the pullback property. -/
structure CompatibleAut where
  target : B ≅ B
  baseAut : base P X ≅ base P X
  comm : baseAut.hom ≫ Base P p = Base P p ≫ Base P target.hom

namespace CompatibleAut

variable {p}

/-- The inverse compatible pair is computed; no inverse-lift hypothesis is added. -/
def symm (a : CompatibleAut (P := P) p) : CompatibleAut (P := P) p where
  target := a.target.symm
  baseAut := a.baseAut.symm
  comm := by
    change a.baseAut.inv ≫ Base P p = Base P p ≫ Base P a.target.inv
    calc a.baseAut.inv ≫ Base P p =
        (a.baseAut.inv ≫ (Base P p ≫ Base P a.target.hom)) ≫ Base P a.target.inv := by
          rw [Category.assoc, Category.assoc, ← Base_comp,
            a.target.hom_inv_id, Base_id, Category.comp_id]
      _ = (a.baseAut.inv ≫ (a.baseAut.hom ≫ Base P p)) ≫ Base P a.target.inv := by
          rw [← a.comm]
      _ = Base P p ≫ Base P a.target.inv := by simp

noncomputable def liftHom (a : CompatibleAut (P := P) p) : X ⟶ X :=
  (hp X (p ≫ a.target.hom) a.baseAut.hom (by simpa only [Base_comp] using a.comm)).choose

theorem liftHom_comp (a : CompatibleAut (P := P) p) :
    a.liftHom hp ≫ p = p ≫ a.target.hom :=
  (hp X (p ≫ a.target.hom) a.baseAut.hom
    (by simpa only [Base_comp] using a.comm)).choose_spec.1.1

theorem liftHom_base (a : CompatibleAut (P := P) p) :
    Base P (a.liftHom hp) = a.baseAut.hom :=
  (hp X (p ≫ a.target.hom) a.baseAut.hom
    (by simpa only [Base_comp] using a.comm)).choose_spec.1.2

/-- The unique compatible lift is an actual automorphism. -/
noncomputable def lift (a : CompatibleAut (P := P) p) : X ≅ X where
  hom := a.liftHom hp
  inv := a.symm.liftHom hp
  hom_inv_id := by
    apply pullback_ext p hp
    · rw [Category.assoc, liftHom_comp]
      change a.liftHom hp ≫ (p ≫ a.target.inv) = (𝟙 X) ≫ p
      rw [← Category.assoc, liftHom_comp]
      simp
    · rw [Base_comp, liftHom_base, liftHom_base]
      change a.baseAut.hom ≫ a.baseAut.inv = Base P (𝟙 X)
      simp
  inv_hom_id := by
    apply pullback_ext p hp
    · rw [Category.assoc, liftHom_comp]
      rw [← Category.assoc, liftHom_comp]
      simp [symm]
    · rw [Base_comp, liftHom_base, liftHom_base]
      change a.baseAut.inv ≫ a.baseAut.hom = Base P (𝟙 X)
      simp

/-- Composition of compatible pairs keeps BOTH base and target actions. -/
def comp (a b : CompatibleAut (P := P) p) : CompatibleAut (P := P) p where
  target := a.target.trans b.target
  baseAut := a.baseAut.trans b.baseAut
  comm := by
    simp only [Iso.trans_hom, Base_comp]
    rw [Category.assoc, b.comm, ← Category.assoc, a.comm, Category.assoc]

/-- Canonical lifting respects composition; hence the recovered transformations
form actions, rather than merely unrelated individually liftable automorphisms. -/
theorem liftHom_comp_pair (a b : CompatibleAut (P := P) p) :
    (a.comp b).liftHom hp = a.liftHom hp ≫ b.liftHom hp := by
  apply pullback_ext p hp
  · rw [liftHom_comp, Category.assoc, liftHom_comp, ← Category.assoc, liftHom_comp]
    simp only [comp, Iso.trans_hom, Category.assoc]
  · rw [liftHom_base, Base_comp, liftHom_base, liftHom_base]
    rfl

/-- The identity pair lifts to the identity automorphism. -/
def refl (p : X ⟶ B) : CompatibleAut (P := P) p where
  target := Iso.refl B
  baseAut := Iso.refl (base P X)
  comm := by simp

@[simp] theorem liftHom_refl : (refl (P := P) p).liftHom hp = 𝟙 X := by
  apply pullback_ext p hp
  · rw [liftHom_comp]
    simp only [refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [liftHom_base]
    simp only [refl, Iso.refl_hom, Base_id]

/-- Full Aut(B)-orbits make this same lift compatible with the structure poly-morphism. -/
noncomputable def structureLift (hpLinear : IsLinear P p)
    (a : CompatibleAut (P := P) p) :
    Object.ofLinear p hpLinear ≅ Object.ofLinear p hpLinear where
  hom := ⟨(a.lift hp).hom, by
    rintro g ⟨b, rfl⟩
    refine ⟨a.target.trans b, ?_⟩
    change p ≫ a.target.hom ≫ b.hom = a.liftHom hp ≫ (p ≫ b.hom)
    simpa only [Category.assoc] using
      congrArg (fun k => k ≫ b.hom) (a.liftHom_comp hp).symm⟩
  inv := ⟨(a.lift hp).inv, by
    rintro g ⟨b, rfl⟩
    refine ⟨a.target.symm.trans b, ?_⟩
    change p ≫ a.target.inv ≫ b.hom = a.symm.liftHom hp ≫ (p ≫ b.hom)
    simpa only [CompatibleAut.symm, Iso.symm_hom, Category.assoc] using
      congrArg (fun k => k ≫ b.hom) (a.symm.liftHom_comp hp).symm⟩
  hom_inv_id := by apply Object.Hom.ext; exact (a.lift hp).hom_inv_id
  inv_hom_id := by apply Object.Hom.ext; exact (a.lift hp).inv_hom_id

/-- The base automorphism can be recovered from the retained structure-category action. -/
theorem structureLift_base (hpLinear : IsLinear P p)
    (a : CompatibleAut (P := P) p) :
    Base P ((a.structureLift hp hpLinear).hom.arrow) = a.baseAut.hom :=
  a.liftHom_base hp

end CompatibleAut

/-- Base deck automorphisms are the actual automorphisms over Base(p). -/
abbrev BaseDeckAut := {a : base P X ≅ base P X // a.hom ≫ Base P p = Base P p}

/-- A base deck automorphism gives a compatible pair, with target fixed. -/
def baseDeckDatum (a : BaseDeckAut (P := P) p) : CompatibleAut (P := P) p where
  target := Iso.refl B
  baseAut := a.1
  comm := by simpa only [Iso.refl_hom, Base_id, Category.comp_id] using a.2

/-- Faithfulness of deck actions is DERIVED from base recovery, not assumed. -/
theorem baseDeck_structureLift_injective (hpLinear : IsLinear P p) :
    Function.Injective (fun a : BaseDeckAut (P := P) p =>
      (baseDeckDatum p a).structureLift hp hpLinear) := by
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  have hb := congrArg (fun e => Base P e.hom.arrow) h
  simp only [CompatibleAut.structureLift_base, baseDeckDatum] at hb
  change a.val.hom = b.val.hom at hb
  exact hb


/-- The source's literal unit group, as base-identity linear automorphisms. -/
abbrev SourceUnitAut (B : C) :=
  {a : B ≅ B // IsBaseIdentity P a.hom ∧ IsLinear P a.hom}

/-- A source unit defines compatible target/base data, with base identity. -/
def unitDatum (a : SourceUnitAut (P := P) B) : CompatibleAut (P := P) p where
  target := a.1
  baseAut := Iso.refl (base P X)
  comm := by
    have h := a.2.1
    change Base P a.1.hom = 𝟙 _ at h
    simp only [Iso.refl_hom, Category.id_comp, h, Category.comp_id]

/-- Faithfulness of the unit action follows from the actual totally epimorphic
Frobenioid category. The unit action is not supplied as an extra faithful-action axiom. -/
theorem unit_structureLift_injective [TotallyEpimorphic C] (hpLinear : IsLinear P p) :
    Function.Injective (fun a : SourceUnitAut (P := P) B =>
      (unitDatum p a).structureLift hp hpLinear) := by
  intro a b h
  apply Subtype.ext
  apply Iso.ext
  apply TotallyEpimorphic.cancel p
  have he := congrArg (fun e => e.hom.arrow) h
  have hc := congrArg (fun e => e ≫ p) he
  change (unitDatum p a).liftHom hp ≫ p = (unitDatum p b).liftHom hp ≫ p at hc
  simpa only [CompatibleAut.liftHom_comp, unitDatum] using hc

/-- The lifted unit is again a source unit on the actual covering object. -/
theorem unit_lift_isUnit (a : SourceUnitAut (P := P) B) :
    ((unitDatum p a).lift hp).hom ∈ Ounits P X := by
  refine ⟨inferInstance, ?_, ?_⟩
  · exact (unitDatum p a).liftHom_base hp
  · exact degFr_of_isIso _

/-- Unit lifts commute with strict structure maps between pullback objects.
This is the mutual compatibility used before passing to the full orbit category. -/
theorem unit_lift_naturality {X' : C} (q : X' ⟶ B) (hq : IsPullback P q)
    (f : X ⟶ X') (hf : f ≫ q = p) (a : SourceUnitAut (P := P) B) :
    ((unitDatum p a).lift hp).hom ≫ f = f ≫ ((unitDatum q a).lift hq).hom := by
  apply pullback_ext q hq
  · change ((unitDatum p a).liftHom hp ≫ f) ≫ q =
      (f ≫ (unitDatum q a).liftHom hq) ≫ q
    rw [Category.assoc, hf, CompatibleAut.liftHom_comp,
      Category.assoc, CompatibleAut.liftHom_comp]
    change p ≫ a.1.hom = f ≫ (q ≫ a.1.hom)
    rw [← Category.assoc, hf]
  · change Base P ((unitDatum p a).liftHom hp ≫ f) =
      Base P (f ≫ (unitDatum q a).liftHom hq)
    simp only [Base_comp, CompatibleAut.liftHom_base, unitDatum,
      Iso.refl_hom, Category.id_comp, Category.comp_id]

end Iut.SourceFaithful.SourceFrobenioidPullbackActions
