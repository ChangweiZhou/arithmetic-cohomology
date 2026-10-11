import RequestProject.Archimedean.AffineOpenSectionAlgebraIso
import RequestProject.Archimedean.KaehlerRingIsoTransport

/-! Original Kähler sections on an actual affine chart identify with the
coordinate-ring Kähler module over the same base. Every scalar action is
transported through the original open immersion's structure-sheaf isomorphism. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

 def affineOpenKaehlerSectionsEquiv :
    ((modulesSpecToSheaf.obj (f.kaehler.restrict j)).presheaf.obj (op ⊤)) ≃ₗ[R]
      KaehlerDifferential k R := by
  let U := j ''ᵁ (⊤ : (Spec R).Opens)
  let S := Γ(X, U)
  letI : Algebra k S := f.sectionsAlgebra U
  let e : S ≃ₐ[k] R := affineOpenSectionsAlgEquiv f j hcomm
  have hU : IsAffineOpen U :=
    (j.isAffineOpen_iff_of_isOpenImmersion).mpr (isAffineOpen_top (Spec R))
  let τ : KaehlerDifferential k S ≃ₗ[S] Γ(f.kaehler, U) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hU)
  letI : Module R (KaehlerDifferential k S) :=
    Module.compHom (KaehlerDifferential k S) e.symm.toRingHom
  let τR : KaehlerDifferential k S ≃ₗ[R]
      ((modulesSpecToSheaf.obj (f.kaehler.restrict j)).presheaf.obj (op ⊤)) :=
    { τ.toEquiv with
      map_add' := τ.map_add
      map_smul' := by
        intro c x
        change τ (e.symm c • x) =
          (j.appIso ⊤).inv
            ((Spec R).presheaf.map (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_top)).op
              ((Scheme.ΓSpecIso R).inv c)) • τ x
        have hid : (homOfLE (show (⊤ : (Spec R).Opens) ≤ ⊤ from le_top)).op = 𝟙 (op ⊤) :=
          Subsingleton.elim _ _
        rw [hid, (Spec R).presheaf.map_id, τ.map_smul]
        rfl }
  exact τR.symm.trans (kaehlerRingIsoTransport k S R e)

end ArithCoh.Archimedean
