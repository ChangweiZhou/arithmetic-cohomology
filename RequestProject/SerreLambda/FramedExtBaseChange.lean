module

public import RequestProject.SerreLambda.ExtFramedCoefficients
public import RequestProject.SerreLambda.EquationYonedaBaseChange

/-! Exact-functor base change of actual Ext commutes with genuine coefficient
frames once their actual tensor squares are proved. The underlying Ext map
is defined before these frames and uses only the genuine endpoint maps. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace ArithCoh.SerreLambda

variable {B S : Type} [CommRing B] [CommRing S] (ρ : B →+* S) (hρ : ρ.Flat)
    {M W : ModuleCat B} {M' W' : ModuleCat S}

/-- The actual exact-functor map with specified genuine source and target
basechange identifications, independently of any coordinate frame. -/
def extOfBaseChangeIsos
    (δM : (ModuleCat.extendScalars ρ).obj M ≅ M')
    (δW : (ModuleCat.extendScalars ρ).obj W ≅ W') (q : ℕ) (x : Ext M W q) :
    Ext M' W' q :=
  ((Ext.mk₀ δM.inv).comp (equationExtExtendScalars ρ hρ x) (zero_add q)).comp
    (Ext.mk₀ δW.hom) (add_zero q)

/-- The actual exact-functor restriction square in source/coefficient frames.
The geometric consumer supplies its two independently proved tensor squares. -/
theorem framedExtEquiv_basechange (I : Ideal B) (J : Ideal S)
    (δM : (ModuleCat.extendScalars ρ).obj M ≅ M')
    (δW : (ModuleCat.extendScalars ρ).obj W ≅ W')
    (eM : M ≅ ModuleCat.of B (B ⧸ I)) (eM' : M' ≅ ModuleCat.of S (S ⧸ J))
    (eW : W ≅ ModuleCat.of B B) (eW' : W' ≅ ModuleCat.of S S)
    (eQ : (ModuleCat.extendScalars ρ).obj (ModuleCat.of B (B ⧸ I)) ≅
      ModuleCat.of S (S ⧸ J))
    (eB : (ModuleCat.extendScalars ρ).obj (ModuleCat.of B B) ≅ ModuleCat.of S S)
    (hM : (ModuleCat.extendScalars ρ).map eM.hom ≫ eQ.hom = δM.hom ≫ eM'.hom)
    (hW : (ModuleCat.extendScalars ρ).map eW.hom ≫ eB.hom = δW.hom ≫ eW'.hom)
    (q : ℕ) (x : Ext M W q) :
    framedExtEquiv J eM' eW' q (extOfBaseChangeIsos ρ hρ δM δW q x) =
      extOfBaseChangeIsos ρ hρ eQ eB q (framedExtEquiv I eM eW q x) := by
  have hsrcIso : (ModuleCat.extendScalars ρ).mapIso eM ≪≫ eQ = δM ≪≫ eM' :=
    Iso.ext hM
  have hsrc : eM'.inv ≫ δM.inv = eQ.inv ≫ (ModuleCat.extendScalars ρ).map eM.inv := by
    simpa only [Iso.trans_inv, CategoryTheory.Functor.mapIso_inv] using
      (congrArg Iso.inv hsrcIso).symm
  simp only [extOfBaseChangeIsos, framedExtEquiv_apply,
    equationExtExtendScalars_comp, equationExtExtendScalars_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, hsrc, ← hW]

/-- An actual raw two-variable square determines restriction through the
already specified source and coefficient isomorphisms. -/
theorem extOfBaseChangeIsos_eq_of_square
    (δM : (ModuleCat.extendScalars ρ).obj M ≅ M')
    (δW : (ModuleCat.extendScalars ρ).obj W ≅ W') (q : ℕ)
    (x : Ext M W q) (x' : Ext M' W' q)
    (hx : (Ext.mk₀ δM.hom).comp x' (zero_add q) =
      (equationExtExtendScalars ρ hρ x).comp (Ext.mk₀ δW.hom) (add_zero q)) :
    x' = extOfBaseChangeIsos ρ hρ δM δW q x := by
  have h := congrArg (fun z => (Ext.mk₀ δM.inv).comp z (zero_add q)) hx
  simpa only [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_third_deg_zero, extOfBaseChangeIsos] using h

end ArithCoh.SerreLambda
