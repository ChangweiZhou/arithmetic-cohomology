module

public import RequestProject.SerreLambda.FramedExtBaseChange
public import RequestProject.SerreLambda.AffineQuotientBaseChange
public import RequestProject.SerreLambda.FramedEquationExtCoordinates

/-! Genuine exact-functor restriction preserves the original signed equation
coordinates. The endpoint maps are the existing quotient and scalar tensor
isomorphisms, and the sign is the proved exterior-adapter sign. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Abelian
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

variable {B S : Type} [CommRing B] [CommRing S] (ρ : B →+* S) (hρ : ρ.Flat)
  {n : ℕ} (f : Fin n → B) (hf : RegularEquationFamily n f)

/-- Original normalized quotient coordinates commute with actual flat restriction. -/
theorem equationExtTopQuotientEquiv_restriction
    (x : Ext (equationSyzygy f 0) (ModuleCat.of B B) n) :
    equationExtTopQuotientEquiv (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
        (equationExtRestriction ρ hρ f x) =
      equationQuotientCoeffMap ρ f (equationExtTopQuotientEquiv f hf x) := by
  obtain ⟨r, rfl⟩ := equationExtTopGenerator_smul_surjective f hf x
  rw [equationExtRestriction_smul, equationExtRestriction_generator,
    map_smul, map_smul, equationExtTopGenerator_normalization,
    equationExtTopGenerator_normalization]
  change Ideal.Quotient.mk _ (ρ r) * 1 =
    equationQuotientCoeffMap ρ f (Ideal.Quotient.mk _ r * 1)
  simp only [mul_one, equationQuotientCoeffMap_mk]

/-- The actual signed module frame commutes with the actual endpoint Ext map. -/
theorem equationExtModuleFrameAtIdeal_basechange
    (I : Ideal B) (J : Ideal S) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) (hIJ : I ≤ J.comap ρ)
    (x : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :
    (equationExtModuleFrameAtIdeal (ρ ∘ f)
      (equationFamily_regular_of_flat ρ hρ f hf) J hfJ).hom
        (extOfBaseChangeIsos ρ hρ
          (equationQuotientBaseChangeAtIdeal ρ I J hρ f hfI hfJ)
          (equationTermExtendScalarsIso ρ 0 0) n x) =
      affineQuotientCoeffMap ρ I J hIJ
        ((equationExtModuleFrameAtIdeal f hf I hfI).hom x) := by
  subst I
  subst J
  rw [equationExtModuleFrameAtIdeal_apply, equationExtModuleFrameAtIdeal_apply]
  change (-1 : S ⧸ familyIdeal (ρ ∘ f)) ^ (n * (n - 1) / 2) *
      equationExtTopQuotientEquiv (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
        (equationExtRestriction ρ hρ f x) = _
  rw [equationExtTopQuotientEquiv_restriction ρ hρ f hf]
  have hm : affineQuotientCoeffMap ρ (familyIdeal f) (familyIdeal (ρ ∘ f)) hIJ =
      equationQuotientCoeffMap ρ f := by
    ext b
    rfl
  rw [hm, map_mul, map_pow, map_neg, map_one]
  rfl

/-- Actual two-variable framed Ext restriction has the prescribed original
signed quotient coordinate, given the two genuine tensor frame squares. -/
theorem framedEquationExtCoordinate_basechange
    (I : Ideal B) (J : Ideal S) (hfI : familyIdeal f = I)
    (hfJ : familyIdeal (ρ ∘ f) = J) (hIJ : I ≤ J.comap ρ)
    {M W : ModuleCat B} {M' W' : ModuleCat S}
    (δM : (ModuleCat.extendScalars ρ).obj M ≅ M')
    (δW : (ModuleCat.extendScalars ρ).obj W ≅ W')
    (eM : M ≅ ModuleCat.of B (B ⧸ I)) (eM' : M' ≅ ModuleCat.of S (S ⧸ J))
    (eW : W ≅ ModuleCat.of B B) (eW' : W' ≅ ModuleCat.of S S)
    (hM : (ModuleCat.extendScalars ρ).map eM.hom ≫
      (equationQuotientBaseChangeAtIdeal ρ I J hρ f hfI hfJ).hom = δM.hom ≫ eM'.hom)
    (hW : (ModuleCat.extendScalars ρ).map eW.hom ≫
      (equationTermExtendScalarsIso ρ 0 0).hom = δW.hom ≫ eW'.hom)
    (x : Ext M W n) :
    framedEquationExtCoordinate (ρ ∘ f) (equationFamily_regular_of_flat ρ hρ f hf)
        J hfJ eM' eW' (extOfBaseChangeIsos ρ hρ δM δW n x) =
      affineQuotientCoeffMap ρ I J hIJ
        (framedEquationExtCoordinate f hf I hfI eM eW x) := by
  unfold framedEquationExtCoordinate
  rw [framedExtEquiv_basechange ρ hρ I J δM δW eM eM' eW eW'
    (equationQuotientBaseChangeAtIdeal ρ I J hρ f hfI hfJ)
    (equationTermExtendScalarsIso ρ 0 0) hM hW]
  exact equationExtModuleFrameAtIdeal_basechange ρ hρ f hf I J hfI hfJ hIJ _

end ArithCoh.SerreLambda
