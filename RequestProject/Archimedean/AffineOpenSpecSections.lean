import RequestProject.Archimedean.AffineSchemePoint

/-! Actual sections of an open equipped with a constructed spectrum isomorphism,
with the original structure-sheaf action kept explicit. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean

theorem originalGammaSpec_inv_pullback {R S : CommRingCat} {X : Scheme}
    (f : R ⟶ S) (g : X ⟶ Spec S) :
    f ≫ (Scheme.ΓSpecIso S).inv ≫ g.appTop =
      (Scheme.ΓSpecIso R).inv ≫ (g ≫ Spec.map f).appTop := by
  simpa only [Category.assoc, Scheme.Hom.comp_appTop] using
    congrArg (fun h => h ≫ g.appTop) (Scheme.ΓSpecIso_inv_naturality f)

theorem originalOpen_ι_appTop_topIso {X : Scheme} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
  rfl

theorem originalRestrict_appTop_topIso {X Y : Scheme} (f : X ⟶ Y) (U : Y.Opens) :
    U.topIso.inv ≫ (f ∣_ U).appTop ≫ (f ⁻¹ᵁ U).topIso.hom = f.app U := by
  have h := congrArg Scheme.Hom.appTop (Scheme.Opens.toSpecΓ_naturality f U)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    Scheme.Opens.toSpecΓ_appTop, Scheme.Opens.toSpecΓ_appTop] at h
  have h' := congrArg (fun g =>
    (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ g ≫ (f ⁻¹ᵁ U).topIso.hom) h
  simpa only [Category.assoc, Scheme.ΓSpecIso_naturality_assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h'.symm

def actualOpenSpecSectionsRingEquiv {X : Scheme} (U : X.Opens) (R : CommRingCat)
    (e : U.toScheme ≅ Spec R) : R ≃+* Γ(X, U) :=
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso e.op ≪≫ U.topIso).commRingCatIsoToRingEquiv

theorem actualOpenSpecSectionsRingEquiv_apply {X : Scheme} (U : X.Opens)
    (R : CommRingCat) (e : U.toScheme ≅ Spec R) (r : R) :
    actualOpenSpecSectionsRingEquiv U R e r =
      ((Scheme.ΓSpecIso R).inv ≫ e.hom.appTop ≫ U.topIso.hom).hom r := rfl

theorem actualOpenSpecSectionsRingEquiv_pullback {X : Scheme} (U : X.Opens)
    {R S : CommRingCat} (e : U.toScheme ≅ Spec S) (f : R ⟶ S) (r : R) :
    actualOpenSpecSectionsRingEquiv U S e (f r) =
      ((Scheme.ΓSpecIso R).inv ≫ (e.hom ≫ Spec.map f).appTop ≫ U.topIso.hom).hom r := by
  have h := congrArg (fun g => (g ≫ U.topIso.hom).hom r)
    (originalGammaSpec_inv_pullback f e.hom)
  simpa only [Category.assoc, actualOpenSpecSectionsRingEquiv_apply,
    CommRingCat.hom_comp, RingHom.comp_apply] using h

end ArithCoh.Archimedean
