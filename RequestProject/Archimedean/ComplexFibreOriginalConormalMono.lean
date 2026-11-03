import RequestProject.Archimedean.ComplexFibreOriginalSmoothConormal
import RequestProject.Archimedean.OriginalGlobalConormalCokernel

/-! The original global conormal differential is a monomorphism on the actual
smooth complex fibre. Its affine splittings are constructed from square-zero
lifting, and the actual affine preimage cover detects injectivity on stalks.
This makes no assertion about singular arithmetic fibres or determinant ranks. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Curves ArithCoh.Projective NumberField

namespace ArithCoh.Archimedean

private theorem originalModules_mono_of_stalks {X : Scheme} {M N : X.Modules}
    (φ : M ⟶ N)
    (h : ∀ x : X, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
      φ.mapPresheaf)) : Mono φ := by
  apply (Scheme.Modules.toPresheaf X).mono_of_mono_map
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro U
  apply ConcreteCategory.mono_of_injective
  exact TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
    (F := ⟨M.presheaf, M.isSheaf⟩) φ.mapPresheaf U.unop (fun x _ => by
      letI := h x
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "gY" =>
  pullback.snd (structureMap (𝓞 K) C.dimension) (complexArithmeticBaseMap K σ)
local notation "gX" => complexFibreMap C σ
local notation "i" => complexFibreProjectiveEmbedding C σ
local notation "hi" => complexFibreProjectiveEmbedding_base C σ

local instance originalConormalMonoClosed : IsClosedImmersion i :=
  complexFibreProjectiveEmbedding_isClosedImmersion C σ

/-- A split monomorphism for the literal original sheaf arrow on each actual
affine preimage, transported through the already checked original carriers. -/
theorem complexFibreOriginalConormal_restrict_isSplitMono
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexProjectiveAmbient C σ).Opens) (hU : IsAffineOpen U) :
    IsSplitMono ((Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
      (originalConormalDifferential gY i)) := by
  letI := (gY).sectionsAlgebra U
  letI := (gX).sectionsAlgebra (i ⁻¹ᵁ U)
  let d := originalAffineConormalDifferentialModule gY gX i hi U hU
  obtain ⟨l, hl⟩ := complexFibreOriginalAffineConormal_retraction C σ hSmooth U hU
  letI : IsSplitMono d := IsSplitMono.mk' {
    retraction := ModuleCat.ofHom l
    id := by apply ModuleCat.hom_ext; exact hl }
  let T := tilde.functor Γ(complexFibre C σ, i ⁻¹ᵁ U)
  let eI := originalClosedConormalAffineCotangentIso gY gX i hi U hU
  let eΩ := originalClosedAffineCotangentSpaceIso gY gX i hi U hU
  let δ := (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
    (originalConormalDifferential gY i)
  have hd : T.map d = eI.inv ≫ δ ≫ eΩ.hom :=
    originalAffineConormalDifferentialModule_map gY gX i hi U hU
  have heq : δ = eI.hom ≫ T.map d ≫ eΩ.inv := by
    rw [hd]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id]
  change IsSplitMono δ
  rw [heq]
  infer_instance

/-- Global injectivity of the actual conormal sheaf differential on the
original smooth complex fibre, using its actual affine preimage cover. -/
theorem complexFibreOriginalConormal_mono
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Mono (originalConormalDifferential gY i) := by
  apply originalModules_mono_of_stalks
  intro x
  obtain ⟨U, y, rfl⟩ := originalAffinePreimageMaps_cover i x
  let f := (U.2.preimage i).fromSpec
  let φ := originalConormalDifferential gY i
  letI : IsSplitMono ((Scheme.Modules.restrictFunctor f).map φ) :=
    complexFibreOriginalConormal_restrict_isSplitMono C σ hSmooth U.1 U.2
  let F := Scheme.Modules.restrictFunctor f ⋙ Scheme.Modules.toPresheaf _ ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat y
  let G := Scheme.Modules.toPresheaf _ ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat (f y)
  letI : IsSplitMono (F.map φ) := by
    dsimp only [F, Functor.comp_map]
    infer_instance
  let e : F ≅ G := Scheme.Modules.restrictStalkNatIso f y
  have heq : G.map φ = e.inv.app _ ≫ F.map φ ≫ e.hom.app _ := by
    rw [e.hom.naturality]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  change Mono (G.map φ)
  rw [heq]
  infer_instance

end ArithCoh.Archimedean
