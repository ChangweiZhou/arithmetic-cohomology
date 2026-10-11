import RequestProject.Reuse.AnthropicKaehlerAffineRestriction
import RequestProject.Reuse.AnthropicKaehlerSmoothBasis
import RequestProject.Reuse.AnthropicAffineSectionBases

/-! A proved affine Kähler basis gives the same actual restricted basis on
all subopens, by formally étale affine restriction and sheaf gluing. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite

namespace ArithCoh.Archimedean

universe u

 theorem affineKaehlerBasis_on_all_subopens
    {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (U : X.Opens) (hU : IsAffineOpen U)
    {n : ℕ} (b : letI := f.sectionsAlgebra U
      Module.Basis (Fin n) Γ(X, U) (KaehlerDifferential R Γ(X, U))) :
    ∀ (V : X.Opens) (hVU : V ≤ U),
      ∃ bV : Module.Basis (Fin n) Γ(X, V) Γ(f.kaehler, V),
        ∀ i, bV i = f.kaehler.presheaf.map (homOfLE hVU).op
          (f.kaehlerToSections U (b i)) := by
  letI := f.sectionsAlgebra U
  apply Scheme.Modules.forall_exists_basis_map_eq_of_forall_isAffineOpen
    f.kaehler (fun i => f.kaehlerToSections U (b i))
  intro V hVU hV
  letI := f.sectionsAlgebra V
  letI : Algebra Γ(X, U) Γ(X, V) := (X.presheaf.map (homOfLE hVU).op).hom.toAlgebra
  letI : IsScalarTower R Γ(X, U) Γ(X, V) :=
    IsScalarTower.of_algebraMap_eq (fun r =>
      AnthropicKaehlerSmoothBasis.algebraMap_sections_eq f hVU r)
  obtain ⟨bV, hbV⟩ :=
    Scheme.Hom.exists_basis_kaehlerDifferential_map_of_isAffineOpen_le f hU hV hVU b
  let τ : KaehlerDifferential R Γ(X, V) ≃ₗ[Γ(X, V)] Γ(f.kaehler, V) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ V)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hV)
  refine ⟨bV.map τ, ?_⟩
  intro i
  rw [Module.Basis.map_apply, hbV]
  exact (AnthropicKaehlerSmoothBasis.res_toSh f hVU
    (show f.kaehlerPresheaf.obj (op U) from b i)).symm

end ArithCoh.Archimedean
