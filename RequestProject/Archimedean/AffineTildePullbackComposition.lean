import RequestProject.Archimedean.AffineTildePullbackCompositionMates

/-! Forward affine pullback composition, extracted from the actual inverse mate
coherence with abstract categorical conversion before geometric substitution. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace ArithCoh.RelativeCanonical

private theorem iso_comp_two_eq_four
    {C : Type*} [Category C] {X Y Z U V W : C}
    (e₁ : X ≅ Y) (e₂ : Y ≅ Z)
    (f₁ : X ≅ U) (f₂ : U ≅ V) (f₃ : V ≅ W) (f₄ : W ≅ Z)
    (h : e₂.inv ≫ e₁.inv = f₄.inv ≫ f₃.inv ≫ f₂.inv ≫ f₁.inv) :
    e₁.hom ≫ e₂.hom = f₁.hom ≫ f₂.hom ≫ f₃.hom ≫ f₄.hom := by
  have he : e₁ ≪≫ e₂ = ((f₁ ≪≫ f₂) ≪≫ f₃) ≪≫ f₄ := Iso.ext_inv h
  simpa only [Iso.trans_hom, Category.assoc] using congrArg Iso.hom he

/-- Objectwise inverse comparison, with its equality type inferred. -/
def affineTildePullbackIso_comp_inv_component
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) (M : ModuleCat.{u} A) :=
  congrArg (fun τ => τ.app M) (affineTildePullbackIso_comp_inv_nat f β)

private theorem whiskered_iso_comp_two_eq_four
    {C D E X Y Z : Type*}
    [Category C] [Category D] [Category E] [Category X] [Category Y] [Category Z]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    {P : X ⥤ Y} {Q : Y ⥤ Z} {R S : X ⥤ Z}
    {T₀ : C ⥤ X} {T₁ : D ⥤ Y} {T₂ : E ⥤ Z}
    (a : T₀ ⋙ P ≅ F ⋙ T₁) (b : T₁ ⋙ Q ≅ G ⋙ T₂)
    (c : T₀ ⋙ R ≅ H ⋙ T₂) (d : H ≅ F ⋙ G)
    (e : P ⋙ Q ≅ S) (k : S ≅ R)
    (h : Functor.whiskerLeft F b.inv ≫ Functor.whiskerRight a.inv Q =
      Functor.whiskerRight d.inv T₂ ≫ c.inv ≫
        Functor.whiskerLeft T₀ k.inv ≫ Functor.whiskerLeft T₀ e.inv)
    (M : C) :
    Q.map (a.hom.app M) ≫ b.hom.app (F.obj M) =
      e.hom.app (T₀.obj M) ≫ k.hom.app (T₀.obj M) ≫
        c.hom.app M ≫ T₂.map (d.hom.app M) := by
  exact iso_comp_two_eq_four
    (Q.mapIso (a.app M)) (b.app (F.obj M))
    (e.app (T₀.obj M)) (k.app (T₀.obj M)) (c.app M)
    (T₂.mapIso (d.app M)) (congrArg (fun τ => τ.app M) h)

/-- Affine tilde/pullback commutes with composition through the actual canonical
pullback and scalar-extension comparisons. No compatibility premise is supplied. -/
def affineTildePullbackIso_comp
    {A T B : CommRingCat.{u}} (f : A ⟶ T) (β : T ⟶ B) (M : ModuleCat.{u} A) :=
  whiskered_iso_comp_two_eq_four
    (affineTildePullbackIso f) (affineTildePullbackIso β)
    (affineTildePullbackIso (f ≫ β)) (ModuleCat.extendScalarsComp f.hom β.hom)
    (Scheme.Modules.pullbackComp (Spec.map β) (Spec.map f))
    (Scheme.Modules.pullbackCongr (Spec.map_comp f β).symm)
    (affineTildePullbackIso_comp_inv_nat f β) M

end ArithCoh.RelativeCanonical
