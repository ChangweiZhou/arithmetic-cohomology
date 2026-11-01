module
public import RequestProject.TwistGeneration.SectionEpimorphismsCore
public import RequestProject.TwistGeneration.AffineDenominators

/-! Genuine affine-open section criteria for module-sheaf epimorphisms. -/
@[expose] public section
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace ArithCoh.TwistGeneration

/-- Restriction along an actual scheme isomorphism is faithful. -/
theorem restrictFunctor_faithful_of_isIso {X Y : Scheme.{u}} (g : Y ⟶ X) [IsIso g] :
    (Scheme.Modules.restrictFunctor g).Faithful := by
  let e : Scheme.Modules.restrictFunctor g ⋙ Scheme.Modules.restrictFunctor (inv g) ≅ 𝟭 X.Modules :=
    (Scheme.Modules.restrictFunctorComp (inv g) g).symm ≪≫
      Scheme.Modules.restrictFunctorCongr (show inv g ≫ g = 𝟙 X by simp) ≪≫
      Scheme.Modules.restrictFunctorId
  exact e.faithful_of_comp

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Surjectivity on an actual affine open gives epimorphy of the actual restricted morphism. -/
theorem epi_restrict_of_affine_sections [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) (U : X.Opens) (hU : IsAffineOpen U)
    (hf : Function.Surjective (f.app U)) :
    Epi ((Scheme.Modules.restrictFunctor U.ι).map f) := by
  haveI : (M.restrict hU.fromSpec).IsQuasicoherent := restrict_isQuasicoherent M hU.fromSpec
  haveI : (N.restrict hU.fromSpec).IsQuasicoherent := restrict_isQuasicoherent N hU.fromSpec
  have hs : Function.Surjective ((moduleSpecΓFunctor (R := Γ(X,U))).map
      ((Scheme.Modules.restrictFunctor hU.fromSpec).map f)) := by
    change Function.Surjective (f.app (hU.fromSpec ''ᵁ ⊤))
    have he : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X,U)).Opens) = U := by simp
    rw [he]
    exact hf
  haveI : Epi ((Scheme.Modules.restrictFunctor hU.fromSpec).map f) :=
    affine_epi_of_surjective_sections _ hs
  let e := Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι
  haveI : Epi (e.hom.app M ≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
        ((Scheme.Modules.restrictFunctor U.ι).map f)) := by
    change Epi (e.hom.app M ≫
      (Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.inv).map f)
    rw [← e.hom.naturality f]
    change Epi ((Scheme.Modules.restrictFunctor hU.fromSpec).map f ≫ e.hom.app N)
    infer_instance
  haveI : Epi ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).map
      ((Scheme.Modules.restrictFunctor U.ι).map f)) := epi_of_epi (e.hom.app M) _
  haveI := restrictFunctor_faithful_of_isIso hU.isoSpec.inv
  exact (Scheme.Modules.restrictFunctor hU.isoSpec.inv).epi_of_epi_map inferInstance

/-- A genuine affine covering and sectionwise surjections detect epimorphy for QC sheaves. -/
theorem epi_of_affine_cover_sections [M.IsQuasicoherent] [N.IsQuasicoherent]
    {I : Type u} (U : I → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcover : (⨆ i, U i) = ⊤) (f : M ⟶ N)
    (hf : ∀ i, Function.Surjective (f.app (U i))) : Epi f := by
  haveI (i : I) : Epi ((Scheme.Modules.restrictFunctor (U i).ι).map f) :=
    epi_restrict_of_affine_sections f (U i) (hU i) (hf i)
  exact epi_of_restrict_cover U hcover f

end ArithCoh.TwistGeneration
