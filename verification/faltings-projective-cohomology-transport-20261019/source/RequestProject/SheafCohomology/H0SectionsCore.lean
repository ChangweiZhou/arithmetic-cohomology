module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Degree-zero sheaf cohomology is sections

Mathlib defines `F.H' n U` (for an abelian sheaf `F` on a site and an object `U`) as
`Ext (ℤ[U]) F n`, where `ℤ[U]` is the sheafification of the free abelian presheaf on `yoneda U`.
Mathlib does not identify `F.H' 0 U` with `F(U)`. We prove it here:

* `H0AddEquiv F U : F.H' 0 U ≃+ F(U)`;
* it is natural in `F` (`H0AddEquiv_mk₀_comp`) and in `U` (`H0AddEquiv_naturality`).

The identification goes through `Ext⁰ = Hom`, the sheafification adjunction, the adjunction
`free ⊣ forget` and the Yoneda lemma. It sends a morphism `φ : ℤ[U] ⟶ F` to `φ(1_U)`.
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite Abelian

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf `ℤ[U]` on the representable presheaf `yoneda U`. -/
abbrev freeYoneda (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}] (U : C) :
    Sheaf J AddCommGrpCat.{v} :=
  (presheafToSheaf J _).obj (yoneda.obj U ⋙ AddCommGrpCat.free)

/-- The tautological section `1_U ∈ ℤ[U](U)`. -/
def gen (U : C) : (freeYoneda J U).val.obj (op U) :=
  (toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).app (op U) (FreeAbelianGroup.of (𝟙 U))

/-- `Hom(ℤ[U], F) ≃ F(U)`, the composite of the sheafification adjunction, `free ⊣ forget` and
the Yoneda lemma. -/
def homEquivSections (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeYoneda J U ⟶ F) ≃ F.val.obj (op U) :=
  ((sheafificationAdjunction J _).homEquiv _ _).trans
    (((AddCommGrpCat.adj.whiskerRight Cᵒᵖ).homEquiv _ _).trans yonedaEquiv)

lemma homEquivSections_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (φ : freeYoneda J U ⟶ F) : homEquivSections U F φ = φ.val.app (op U) (gen U) := by
  simp [homEquivSections, gen, yonedaEquiv]
  rfl

/-- `Hom(ℤ[U], F) ≃+ F(U)`, given by `φ ↦ φ(1_U)`. -/
def homAddEquivSections (U : C) (F : Sheaf J AddCommGrpCat.{v}) :
    (freeYoneda J U ⟶ F) ≃+ F.val.obj (op U) where
  toEquiv := homEquivSections U F
  map_add' φ ψ := by
    simp only [Equiv.toFun_as_coe, homEquivSections_apply]
    rfl

lemma homAddEquivSections_apply (U : C) (F : Sheaf J AddCommGrpCat.{v})
    (φ : freeYoneda J U ⟶ F) : homAddEquivSections U F φ = φ.val.app (op U) (gen U) :=
  homEquivSections_apply U F φ

/-- The map `ℤ[V] ⟶ ℤ[U]` induced by `f : V ⟶ U` sends `1_V` to the restriction of `1_U`. -/
lemma freeYoneda_map_gen {U V : C} (f : V ⟶ U) :
    ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf J _).map f).val.app (op V) (gen V) =
      (freeYoneda J U).val.map f.op (gen U) := by
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J
    (Functor.whiskerRight (yoneda.map f) AddCommGrpCat.free)) (op V)) (FreeAbelianGroup.of (𝟙 V))
  have h2 := ConcreteCategory.congr_hom
    ((toSheafify J (yoneda.obj U ⋙ AddCommGrpCat.free)).naturality f.op) (FreeAbelianGroup.of (𝟙 U))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
  refine h1.symm.trans (Eq.trans ?_ h2)
  congr 1
  change FreeAbelianGroup.map _ (FreeAbelianGroup.of _) = FreeAbelianGroup.map _ (FreeAbelianGroup.of _)
  simp only [FreeAbelianGroup.map_of_apply]
  congr 1
  simp

variable [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- **Degree-zero sheaf cohomology is sections**: `H⁰(U, F) ≃+ F(U)`. -/
def H0AddEquiv (F : Sheaf J AddCommGrpCat.{v}) (U : C) :
    F.H' 0 U ≃+ F.val.obj (op U) :=
  Ext.addEquiv₀.trans (homAddEquivSections U F)

lemma H0AddEquiv_mk₀ (F : Sheaf J AddCommGrpCat.{v}) (U : C) (φ : freeYoneda J U ⟶ F) :
    H0AddEquiv F U (Ext.mk₀ φ) = φ.val.app (op U) (gen U) := by
  change homAddEquivSections U F (Ext.homEquiv₀ (Ext.mk₀ φ)) = _
  rw [show Ext.homEquiv₀ (Ext.mk₀ φ) = φ from Ext.homEquiv₀.right_inv φ]
  exact homAddEquivSections_apply U F φ

/-- Naturality of `H⁰ ≃ sections` in the sheaf. -/
lemma H0AddEquiv_comp_mk₀ {F F' : Sheaf J AddCommGrpCat.{v}} (U : C) (x : F.H' 0 U)
    (ψ : F ⟶ F') :
    H0AddEquiv F' U (x.comp (Ext.mk₀ ψ) (add_zero 0)) = ψ.val.app (op U) (H0AddEquiv F U x) := by
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x
  change H0AddEquiv F' U ((Ext.mk₀ φ).comp (Ext.mk₀ ψ) (add_zero 0)) =
    ψ.val.app (op U) (H0AddEquiv F U (Ext.mk₀ φ))
  rw [Ext.mk₀_comp_mk₀, H0AddEquiv_mk₀, H0AddEquiv_mk₀]
  rfl

/-- Naturality of `H⁰ ≃ sections` in the open: restriction in `H⁰` is restriction of sections. -/
lemma H0AddEquiv_naturality (F : Sheaf J AddCommGrpCat.{v}) {U V : C} (f : V ⟶ U)
    (x : F.H' 0 U) :
    H0AddEquiv F V ((F.cohomologyPresheaf 0).map f.op x) = F.val.map f.op (H0AddEquiv F U x) := by
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x
  change H0AddEquiv F V ((Ext.mk₀ _).comp (Ext.mk₀ φ) (zero_add 0)) =
    F.val.map f.op (H0AddEquiv F U (Ext.mk₀ φ))
  rw [Ext.mk₀_comp_mk₀, H0AddEquiv_mk₀, H0AddEquiv_mk₀, Sheaf.comp_val, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  erw [freeYoneda_map_gen f]
  exact ConcreteCategory.congr_hom (φ.val.naturality f.op) (gen U)

end ArithCoh.SheafCoh
