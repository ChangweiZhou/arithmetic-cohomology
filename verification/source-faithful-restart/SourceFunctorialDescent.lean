import Mathlib.CategoryTheory.Equivalence

/-!
# Functorial descent with retained input/output gluing

Source: Essential Logical Structure, Section 3.9, pp.140-142:
`Phi` descends along the original-to-underlying-data functor `U` precisely
when it is naturally isomorphic to `U` followed by a functor `Psi`.
Section 3.11, FrgInv/GluDt, p.164, requires retaining the gluing data.

This file formalizes that GENERAL definition using genuine categories,
functors, natural isomorphisms and isomorphism-comma fibres. An object in
the fibre retains its original input and its actual gluing isomorphism to
the fixed target. Descent transports this isomorphism and satisfies its
commuting equation; it does not choose an unrelated target isomorphism.

Scope: categorical infrastructure of the source definition. No category
here is asserted to be an arithmetic prime-strip category. Constructing
the actual IUT functors and their natural comparison remains necessary
before applying these lemmas to APT/IPL. In particular, a natural comparison
is an explicit input to the lemmas, never manufactured from objectwise
isomorphisms or assumed under the name of Corollary 3.12.
-/

universe vC vD vE vT uC uD uE uT

namespace Iut.SourceFaithful.SourceFunctorialDescent

open CategoryTheory CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {E : Type uE} [Category.{vE} E]
variable {T : Type uT} [Category.{vT} T]

/-- The actual functor and natural comparison in the source's definition of descent. -/
structure Descent (U : C ⥤ D) (Phi : C ⥤ E) where
  descended : D ⥤ E
  comparison : Phi ≅ U ⋙ descended

/-- The source's existential descent condition, with no choices suppressed. -/
def DescendsAlong (U : C ⥤ D) (Phi : C ⥤ E) : Prop :=
  Nonempty (Descent U Phi)

theorem descendsAlong_iff (U : C ⥤ D) (Phi : C ⥤ E) :
    DescendsAlong U Phi ↔ ∃ Psi : D ⥤ E, Nonempty (Phi ≅ U ⋙ Psi) := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.descended, ⟨d.comparison⟩⟩
  · rintro ⟨Psi, ⟨alpha⟩⟩
    exact ⟨⟨Psi, alpha⟩⟩

/-- Composing a descent with a further construction retains a natural comparison. -/
def Descent.postcompose {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) (F : E ⥤ T) : Descent U (Phi ⋙ F) where
  descended := d.descended ⋙ F
  comparison := isoWhiskerRight d.comparison F ≪≫
    Functor.associator U d.descended F

/-- The isomorphism-comma fibre over a FIXED target, retaining the actual link. -/
structure Linked (F : C ⥤ E) (B : E) where
  original : C
  link : F.obj original ≅ B

namespace Linked

variable {F : C ⥤ E} {B : E}

/-- Morphisms must respect the retained gluing, not merely the endpoints. -/
@[ext] structure Hom (X Y : Linked F B) where
  underlying : X.original ⟶ Y.original
  comm : F.map underlying ≫ Y.link.hom = X.link.hom

instance : Category (Linked F B) where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.original, by simp⟩
  comp f g := ⟨f.underlying ≫ g.underlying, by
    rw [F.map_comp, Category.assoc, g.comm, f.comm]⟩
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp [Category.assoc]

/-- Forgetting the link retains the original input. -/
def forget (F : C ⥤ E) (B : E) : Linked F B ⥤ C where
  obj X := X.original
  map f := f.underlying

instance : (forget F B).Faithful where
  map_injective := fun h => Hom.ext h

/-- Re-express the SAME glued input through a natural comparison of algorithms. -/
def reexpress {G : C ⥤ E} (alpha : F ≅ G) (B : E) : Linked F B ⥤ Linked G B where
  obj X := ⟨X.original, (alpha.app X.original).symm ≪≫ X.link⟩
  map f := ⟨f.underlying, by
    change G.map f.underlying ≫ (alpha.inv.app _ ≫ _) = _
    rw [← Category.assoc, alpha.inv.naturality, Category.assoc, f.comm]
    rfl⟩

@[simp] theorem reexpress_original {G : C ⥤ E} (alpha : F ≅ G) (X : Linked F B) :
    ((reexpress alpha B).obj X).original = X.original := rfl

@[simp] theorem reexpress_underlying {G : C ⥤ E} (alpha : F ≅ G)
    {X Y : Linked F B} (f : X ⟶ Y) :
    ((reexpress alpha B).map f).underlying = f.underlying := rfl

/-- The crucial triangle: composing the comparison with the transported link
recovers the ORIGINAL link to the fixed target. -/
@[simp] theorem reexpress_link_commutes {G : C ⥤ E} (alpha : F ≅ G)
    (X : Linked F B) :
    alpha.hom.app X.original ≫ ((reexpress alpha B).obj X).link.hom = X.link.hom := by
  change alpha.hom.app _ ≫ (alpha.inv.app _ ≫ _) = _
  simp

/-- Every permissible fixed-target link is transported; no representative is selected. -/
def linkEquiv {G : C ⥤ E} (alpha : F ≅ G) (A : C) (B : E) :
    (F.obj A ≅ B) ≃ (G.obj A ≅ B) where
  toFun k := (alpha.app A).symm ≪≫ k
  invFun k := alpha.app A ≪≫ k
  left_inv k := by ext; simp
  right_inv k := by ext; simp

/-- Postcomposition by EVERY target automorphism commutes with transport.
Thus a full target orbit is retained, not collapsed to a chosen isomorphism. -/
theorem linkEquiv_postcompose {G : C ⥤ E} (alpha : F ≅ G) (A : C) (B : E)
    (k : F.obj A ≅ B) (a : B ≅ B) :
    linkEquiv alpha A B (k ≪≫ a) = linkEquiv alpha A B k ≪≫ a := by
  ext
  simp [linkEquiv]

/-- All gluing-preserving endomorphisms remain gluing-preserving after transport. -/
theorem stabilizer_preserved {G : C ⥤ E} (alpha : F ≅ G) (X : Linked F B)
    (f : X.original ⟶ X.original) (hf : F.map f ≫ X.link.hom = X.link.hom) :
    G.map f ≫ ((reexpress alpha B).obj X).link.hom =
      ((reexpress alpha B).obj X).link.hom :=
  ((reexpress alpha B).map (show X ⟶ X from ⟨f, hf⟩)).comm

/-- A change of comparison is explicitly recorded by its relative automorphism.
The two transported links are not asserted to be equal. -/
theorem change_comparison {G : C ⥤ E} (alpha beta : F ≅ G) (X : Linked F B) :
    (beta.inv.app X.original ≫ alpha.hom.app X.original) ≫
      ((reexpress alpha B).obj X).link.hom =
      ((reexpress beta B).obj X).link.hom := by
  change (_ ≫ _) ≫ (alpha.inv.app _ ≫ _) = beta.inv.app _ ≫ _
  simp

/-- Apply an already constructed underlying-data functor to a glued object. -/
def along (U : C ⥤ D) (Psi : D ⥤ E) (B : E) :
    Linked (U ⋙ Psi) B ⥤ Linked Psi B where
  obj X := ⟨U.obj X.original, X.link⟩
  map f := ⟨U.map f.underlying, f.comm⟩
  map_id X := by
    apply Hom.ext
    exact U.map_id X.original
  map_comp f g := by
    apply Hom.ext
    exact U.map_comp f.underlying g.underlying

end Linked

/-- A genuine descent datum yields a construction on the retained glued data.
The target is fixed by the type, and the original link satisfies the triangle below. -/
def Descent.onLinked {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) (B : E) : Linked Phi B ⥤ Linked d.descended B :=
  Linked.reexpress d.comparison B ⋙ Linked.along U d.descended B

@[simp] theorem Descent.onLinked_original {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) {B : E} (X : Linked Phi B) :
    ((d.onLinked B).obj X).original = U.obj X.original := rfl

/-- This is an equality involving the GIVEN original gluing, not an existential
claim that some unrelated link between isomorphic endpoints can be chosen. -/
theorem Descent.onLinked_retains_gluing {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) {B : E} (X : Linked Phi B) :
    d.comparison.hom.app X.original ≫ ((d.onLinked B).obj X).link.hom = X.link.hom :=
  Linked.reexpress_link_commutes d.comparison X

/-- GluDt: retain the part which is actually glued by an explicit functor.
Postcomposing the natural descent comparison transports that same gluing. -/
def Descent.onRetainedLink {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) (retained : E ⥤ T) (B : T) :
    Linked (Phi ⋙ retained) B ⥤ Linked (d.descended ⋙ retained) B :=
  (d.postcompose retained).onLinked B

/-- The retained gluing is preserved relative to the mapped comparison,
including when only a specified part of the reconstruction is glued. -/
theorem Descent.onRetainedLink_commutes {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) (retained : E ⥤ T) {B : T}
    (X : Linked (Phi ⋙ retained) B) :
    retained.map (d.comparison.hom.app X.original) ≫
      ((d.onRetainedLink retained B).obj X).link.hom = X.link.hom := by
  have h := (d.postcompose retained).onLinked_retains_gluing X
  change (retained.map (d.comparison.hom.app X.original) ≫ 𝟙 _) ≫
    ((d.onRetainedLink retained B).obj X).link.hom = X.link.hom at h
  simpa only [Category.comp_id] using h

/-- An independently PRESCRIBED link is compatible exactly when it agrees
with the transported link. The automatic transport lemma cannot establish
this agreement with a separately specified IPL path. -/
theorem Descent.prescribed_link_iff {U : C ⥤ D} {Phi : C ⥤ E}
    (d : Descent U Phi) (retained : E ⥤ T) {B : T}
    (X : Linked (Phi ⋙ retained) B)
    (prescribed : (d.descended ⋙ retained).obj (U.obj X.original) ≅ B) :
    (retained.map (d.comparison.hom.app X.original) ≫ prescribed.hom = X.link.hom) ↔
      prescribed = ((d.onRetainedLink retained B).obj X).link := by
  constructor
  · intro h
    apply Iso.ext
    apply (cancel_epi (retained.map (d.comparison.hom.app X.original))).1
    exact h.trans (d.onRetainedLink_commutes retained X).symm
  · intro h
    rw [h]
    exact d.onRetainedLink_commutes retained X

end Iut.SourceFaithful.SourceFunctorialDescent
