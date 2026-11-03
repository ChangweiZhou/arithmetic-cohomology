import RequestProject.Archimedean.OriginalAffineKaehlerUnit

/-! Literal inverse-coordinate values of the canonical original affine
Kähler comparison, including differentials of actual structural sections. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

theorem affineOpenKaehlerTildeIso_inv_section
    (s : Γ(f.kaehler.restrict j, ⊤)) :
    (affineOpenKaehlerTildeIso f j hcomm).inv.app ⊤ s =
      (tilde.isoTop (ModuleCat.of R (KaehlerDifferential k R))).hom
        (affineOpenKaehlerSectionsEquiv f j hcomm s) := by
  let e := affineOpenKaehlerTildeIso f j hcomm
  let c := affineOpenKaehlerSectionsEquiv f j hcomm
  have h := ConcreteCategory.congr_hom
    (affineOpenKaehlerTildeIso_unit f j hcomm) (c s)
  change e.hom.app ⊤
      ((tilde.isoTop (ModuleCat.of R (KaehlerDifferential k R))).hom (c s)) =
      c.symm (c s) at h
  rw [c.symm_apply_apply] at h
  have hi := congrArg (fun z => e.inv.app ⊤ z) h
  change (e.hom ≫ e.inv).app ⊤
    ((tilde.isoTop (ModuleCat.of R (KaehlerDifferential k R))).hom (c s)) =
    e.inv.app ⊤ s at hi
  rw [e.hom_inv_id] at hi
  simpa only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hi.symm

theorem affineOpenKaehlerTildeIso_inv_D (a : Γ(X, j ''ᵁ ⊤)) :
    letI : Algebra k Γ(X, j ''ᵁ ⊤) := f.sectionsAlgebra (j ''ᵁ ⊤)
    (affineOpenKaehlerTildeIso f j hcomm).inv.app ⊤
      (f.kaehlerToSections (j ''ᵁ ⊤) (KaehlerDifferential.D k Γ(X, j ''ᵁ ⊤) a)) =
      (tilde.isoTop (ModuleCat.of R (KaehlerDifferential k R))).hom
        (KaehlerDifferential.D k R (affineOpenSectionsAlgEquiv f j hcomm a)) := by
  letI : Algebra k Γ(X, j ''ᵁ ⊤) := f.sectionsAlgebra (j ''ᵁ ⊤)
  rw [affineOpenKaehlerTildeIso_inv_section, affineOpenKaehlerSectionsEquiv_D]

end ArithCoh.Archimedean
