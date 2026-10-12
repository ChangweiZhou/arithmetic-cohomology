import RequestProject.Archimedean.AffineOpenKaehlerSections

/-! The actual affine Kähler comparison sends the differential of every
original structural section to the differential of its actual coordinate-ring
image. This fixes the normalization used to compare local adjunction maps. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k)) {R : CommRingCat.{u}} [Algebra k R]
  (j : Spec R ⟶ X) [IsOpenImmersion j]
  (hcomm : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))

 theorem affineOpenKaehlerSectionsEquiv_D (a : Γ(X, j ''ᵁ ⊤)) :
    letI : Algebra k Γ(X, j ''ᵁ ⊤) := f.sectionsAlgebra (j ''ᵁ ⊤)
    affineOpenKaehlerSectionsEquiv f j hcomm
      (f.kaehlerToSections (j ''ᵁ ⊤) (KaehlerDifferential.D k Γ(X, j ''ᵁ ⊤) a)) =
      KaehlerDifferential.D k R (affineOpenSectionsAlgEquiv f j hcomm a) := by
  let U := j ''ᵁ (⊤ : (Spec R).Opens)
  let S := Γ(X, U)
  letI : Algebra k S := f.sectionsAlgebra U
  let e : S ≃ₐ[k] R := affineOpenSectionsAlgEquiv f j hcomm
  have hU : IsAffineOpen U :=
    (j.isAffineOpen_iff_of_isOpenImmersion).mpr (isAffineOpen_top (Spec R))
  let τ : KaehlerDifferential k S ≃ₗ[S] Γ(f.kaehler, U) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ U)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hU)
  change kaehlerRingIsoTransport k S R e
    (τ.symm (τ (KaehlerDifferential.D k S a))) = _
  rw [τ.symm_apply_apply]
  exact kaehlerRingIsoTransport_D k S R e a

end ArithCoh.Archimedean
