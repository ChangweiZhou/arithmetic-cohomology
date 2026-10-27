import Mathlib.CategoryTheory.Adjunction.CompositionIso
/-! SOURCE ONLY. Mate formulas for the SAME canonical pullback-composition
comparison. These are the categorical consumers for all-level source line maps. -/
namespace Iut.SourceFaithful.AdjunctionCompositeMates
open CategoryTheory
universe u₀ u₁ u₂ v₀ v₁ v₂
variable {C₀ : Type u₀} [Category.{v₀} C₀] {C₁ : Type u₁} [Category.{v₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂]
  {L : C₀ ⥤ C₁} {P : C₁ ⥤ C₀} {M : C₁ ⥤ C₂} {Q : C₂ ⥤ C₁}
  {H : C₀ ⥤ C₂} {R : C₂ ⥤ C₀}

/-- Taking the mate of actual consecutive maps is composing their mates. -/
theorem comp_homEquiv_maps (a : L ⊣ P) (b : M ⊣ Q)
    {X : C₀} {Y : C₁} {Z : C₂} (u : L.obj X ⟶ Y) (v : M.obj Y ⟶ Z) :
    (a.comp b).homEquiv X Z (M.map u ≫ v) =
      a.homEquiv X Y u ≫ P.map (b.homEquiv Y Z v) := by
  rw [Adjunction.comp_homEquiv]
  change a.homEquiv X (Q.obj Z) (b.homEquiv (L.obj X) Z (M.map u ≫ v)) = _
  exact (congrArg (fun z ↦ a.homEquiv X (Q.obj Z) z)
    (b.homEquiv_naturality_left u v)).trans
      (a.homEquiv_naturality_right u (b.homEquiv Y Z v))

/-- The inverse of the actual canonical left-adjoint composition Iso has the
original right-composition comparison as its mate, for arbitrary coefficients. -/
theorem compIso_inv_adjoint (a : L ⊣ P) (b : M ⊣ Q) (c : H ⊣ R)
    (ρ : Q ⋙ P ≅ R) (X : C₀) (Z : C₂) (h : M.obj (L.obj X) ⟶ Z) :
    c.homEquiv X Z
        ((Adjunction.leftAdjointCompIso a b c ρ).inv.app X ≫ h) =
      (a.comp b).homEquiv X Z h ≫ ρ.hom.app Z := by
  let compIso := Adjunction.leftAdjointCompIso a b c ρ
  let A := M.obj (L.obj X)
  let δ : H.obj X ⟶ A := compIso.inv.app X
  let ηc : X ⟶ R.obj (H.obj X) := c.unit.app X
  let ηab : X ⟶ P.obj (Q.obj A) := (a.comp b).unit.app X
  let β (T : C₂) : P.obj (Q.obj T) ⟶ R.obj T := ρ.hom.app T
  have hu : ηab ≫ (conjugateEquiv (a.comp b) c compIso.inv).app A = ηc ≫ R.map δ :=
    CategoryTheory.unit_conjugateEquiv (a.comp b) c compIso.inv X
  have ht : conjugateEquiv (a.comp b) c compIso.inv = ρ.hom :=
    Adjunction.conjugateEquiv_leftAdjointCompIso_inv a b c ρ
  have hc : (conjugateEquiv (a.comp b) c compIso.inv).app A = β A :=
    congrArg (fun γ : Q ⋙ P ⟶ R ↦ γ.app A) ht
  have hu' : ηc ≫ R.map δ = ηab ≫ β A :=
    hu.symm.trans (congrArg (fun z ↦ ηab ≫ z) hc)
  have hn : P.map (Q.map h) ≫ β Z = β A ≫ R.map h := ρ.hom.naturality h
  change ηc ≫ R.map (δ ≫ h) = (ηab ≫ P.map (Q.map h)) ≫ β Z
  calc
    _ = (ηc ≫ R.map δ) ≫ R.map h :=
      (congrArg (fun z ↦ ηc ≫ z) (R.map_comp δ h)).trans
        (Category.assoc ηc (R.map δ) (R.map h)).symm
    _ = (ηab ≫ β A) ≫ R.map h := congrArg (fun z ↦ z ≫ R.map h) hu'
    _ = ηab ≫ (P.map (Q.map h) ≫ β Z) :=
      (Category.assoc _ _ _).trans (congrArg (fun z ↦ ηab ≫ z) hn.symm)
    _ = (ηab ≫ P.map (Q.map h)) ≫ β Z := (Category.assoc _ _ _).symm

end Iut.SourceFaithful.AdjunctionCompositeMates
#print axioms Iut.SourceFaithful.AdjunctionCompositeMates.comp_homEquiv_maps
#print axioms Iut.SourceFaithful.AdjunctionCompositeMates.compIso_inv_adjoint
