module

public import RequestProject.Mumford.AtlasFiniteModel
public import RequestProject.Mumford.TensorTotalLeftQuasiIso

/-! The two actual finite curve models compare quasi-isomorphically to the
actual full atlas tensor total. Flatness concerns their original terms, never
their cohomology modules. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory NumberField HomologicalComplex
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped ZeroObject TensorProduct

namespace ArithCoh.Mumford.AtlasFiniteTensor
open AtlasFiniteModel AtlasCechTotal TensorTotalQuasiIso TensorTotalLeftQuasiIso

section AbstractModel
variable {R : Type} [CommRing R]
  {P0 P1 : Type} [AddCommGroup P0] [AddCommGroup P1] [Module R P0] [Module R P1]
  (d : P0 →ₗ[R] P1)

abbrev modelComplex := (twoTermCochain d).extend ComplexShape.embeddingUpNat

theorem modelComplex_isZero (p : ℤ) (hp : p < 0 ∨ (1 : ℤ) < p) :
    IsZero ((modelComplex d).X p) := by
  by_cases hnonneg : 0 ≤ p
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = p := ⟨p.toNat, by omega⟩
    apply ((twoTermCochain d).extendXIso ComplexShape.embeddingUpNat hq).isZero_iff.mpr
    rcases q with _ | _ | q
    · omega
    · omega
    · exact isZero_zero (ModuleCat R)
  · exact (twoTermCochain d).isZero_extend_X ComplexShape.embeddingUpNat p
      (fun q => by change (q : ℤ) ≠ p; omega)

theorem modelComplex_term_flat [Module.Projective R P0] [Module.Projective R P1]
    (p : Fin 2) : Module.Flat R ((modelComplex d).X (p : ℤ)) := by
  fin_cases p
  · letI : Module.Flat R ((twoTermCochain d).X 0) := by
      change Module.Flat R P0
      infer_instance
    exact Module.Flat.of_linearEquiv
      (((twoTermCochain d).extendXIso ComplexShape.embeddingUpNat (i := 0) rfl).toLinearEquiv)
  · letI : Module.Flat R ((twoTermCochain d).X 1) := by
      change Module.Flat R P1
      infer_instance
    exact Module.Flat.of_linearEquiv
      (((twoTermCochain d).extendXIso ComplexShape.embeddingUpNat (i := 1) rfl).toLinearEquiv)

end AbstractModel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
  (U : FiniteAffineCover C.X) [LinearOrder U.ι] [Fintype U.ι]
  (M : FiniteProjectiveModel (𝓞 K) (atlasTruncation C L U))

abbrev atlasModelToFullZ : modelComplex M.d ⟶ (atlasFunctorZ C.f U).obj L :=
  HomologicalComplex.extendMap (atlasModelToFull C L U M) ComplexShape.embeddingUpNat

theorem atlasModelToFullZ_quasiIso (hL : LocallyRankOne L) (A : LineBundleAtlas L U) :
    QuasiIso (atlasModelToFullZ C L U M) := by
  haveI := atlasModelToFull_quasiIso C L U hL A M
  infer_instance

/-- This is the actual tensor of both original model maps. -/
abbrev atlasModelTensorToFullZ :
    HomologicalComplex.tensorObj (modelComplex M.d) (modelComplex M.d) ⟶
      HomologicalComplex.tensorObj ((atlasFunctorZ C.f U).obj L) ((atlasFunctorZ C.f U).obj L) :=
  HomologicalComplex.tensorHom (atlasModelToFullZ C L U M) (atlasModelToFullZ C L U M)

theorem atlasModelTensorToFullZ_factorization :
    atlasModelTensorToFullZ C L U M =
      HomologicalComplex.tensorHom (𝟙 (modelComplex M.d)) (atlasModelToFullZ C L U M) ≫
        HomologicalComplex.tensorHom (atlasModelToFullZ C L U M) (𝟙 ((atlasFunctorZ C.f U).obj L)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  simp only [atlasModelTensorToFullZ, HomologicalComplex.tensorHom, HomologicalComplex.comp_f,
    Category.assoc, ι_mapBifunctorMap_assoc, ι_mapBifunctorMap,
    HomologicalComplex.id_f, Functor.map_id, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  simpa only [Category.assoc, curriedTensor_map_app, curriedTensor_obj_map,
    id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] using congrArg
    (fun t => t ≫ ιMapBifunctor ((atlasFunctorZ C.f U).obj L)
      ((atlasFunctorZ C.f U).obj L) (curriedTensor (ModuleCat (𝓞 K))) (.up ℤ) p q n hpq)
    (NatTrans.naturality ((curriedTensor (ModuleCat (𝓞 K))).map
      ((atlasModelToFullZ C L U M).f p)) ((atlasModelToFullZ C L U M).f q)).symm

/-- Both finite projective factors retain the actual geometric target and all
cohomological degrees, including the tensor total's degree two. -/
theorem atlasModelTensorToFullZ_quasiIso (hL : LocallyRankOne L)
    (A : LineBundleAtlas L U) : QuasiIso (atlasModelTensorToFullZ C L U M) := by
  haveI := atlasModelToFullZ_quasiIso C L U M hL A
  haveI := C.flat
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated C
  haveI := tensorHom_right_quasiIso (modelComplex M.d) 1 (modelComplex_isZero M.d)
    (modelComplex_term_flat M.d) (atlasModelToFullZ C L U M)
  haveI := tensorHom_left_quasiIso ((atlasFunctorZ C.f U).obj L) (Fintype.card U.ι)
    (fun p hp => SerreCechTotalCoordinates.extend_isZero ((atlasFunctor C.f U).obj L)
      (Fintype.card U.ι) (atlasFunctor_term_isZero C.f U L) p hp)
    (fun p => atlasFunctorZ_term_flat C.f L U A p.val) (atlasModelToFullZ C L U M)
  rw [atlasModelTensorToFullZ_factorization]
  exact quasiIso_comp _ _

end ArithCoh.Mumford.AtlasFiniteTensor
