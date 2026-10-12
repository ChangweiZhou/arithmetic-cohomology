import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual affine-chart tensor coordinates for an arbitrary base change over
an affine base. The scalar structure is the original structure-map action on
sections. This construction applies in particular to the complex projective
ambient scheme; no relative-dimension or chart-isomorphism premise is added. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {R S : Type} [CommRing R] [CommRing S] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (σ : R →+* S) (U : X.Opens)

def affineBaseChangeChartOpen : (pullback f (Spec.map (CommRingCat.ofHom σ))).Opens :=
  pullback.fst f (Spec.map (CommRingCat.ofHom σ)) ⁻¹ᵁ U

theorem sectionsAlgebra_spec (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U))) = hU.fromSpec ≫ f := by
  letI := f.sectionsAlgebra U
  change Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
    f.appLE ⊤ U (by simp)) = _
  rw [Spec.map_comp]
  simpa only [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] using
    (IsAffineOpen.SpecMap_appLE_fromSpec f
      (isAffineOpen_top (Spec (CommRingCat.of R))) hU (by simp))

theorem affineBaseChangeChart_isPullback :
    IsPullback
      (pullback.fst f (Spec.map (CommRingCat.ofHom σ)) ∣_ U)
      ((affineBaseChangeChartOpen f σ U).ι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom σ)))
      (U.ι ≫ f) (Spec.map (CommRingCat.ofHom σ)) :=
  (isPullback_morphismRestrict (pullback.fst f (Spec.map (CommRingCat.ofHom σ))) U).paste_vert
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom σ)))

def affineBaseChangeChartTensorIso (hU : IsAffineOpen U) :
    letI := σ.toAlgebra
    letI := f.sectionsAlgebra U
    (affineBaseChangeChartOpen f σ U).toScheme ≅
      Spec (CommRingCat.of (S ⊗[R] Γ(X, U))) := by
  letI := σ.toAlgebra
  letI := f.sectionsAlgebra U
  have h : IsPullback
      ((affineBaseChangeChartOpen f σ U).ι ≫ pullback.snd f (Spec.map (CommRingCat.ofHom σ)))
      ((pullback.fst f (Spec.map (CommRingCat.ofHom σ)) ∣_ U) ≫ hU.isoSpec.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap R S)))
      (Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))) := by
    refine (affineBaseChangeChart_isPullback f σ U).flip.of_iso
      (Iso.refl _) (Iso.refl _) hU.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl
    · change (U.ι ≫ f) ≫ 𝟙 _ = hU.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, U)))
      rw [sectionsAlgebra_spec f U hU]
      simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
        Category.comp_id]
  exact h.isoPullback ≪≫ pullbackSpecIso R S Γ(X, U)

end ArithCoh.Archimedean
