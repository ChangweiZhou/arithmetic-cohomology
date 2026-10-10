module

public import RequestProject.Mumford.SurfaceFiniteCochain
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Actual finite three-term models of the same complex compare over their
original geometric target, uniquely up to chain homotopy. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject DerivedCategory

namespace ArithCoh.Mumford.SurfaceProjectiveComparison
open SurfaceFiniteModel SurfaceFiniteCochain

variable {R C0 C1 C2 : Type} [CommRing R]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup C2] [Module R C2]
  (d0 : C0 →ₗ[R] C1) (d1 : C1 →ₗ[R] C2) (hd : d1 ∘ₗ d0 = 0)

def modelZ (M : FiniteThreeTermModel d0 d1 hd) : CochainComplex (ModuleCat R) ℤ :=
  (finiteModelCochain d0 d1 hd M).extend ComplexShape.embeddingUpNat

def geometricZ : CochainComplex (ModuleCat R) ℤ :=
  (threeTermCochain d0 d1 hd).extend ComplexShape.embeddingUpNat

def modelToGeometricZ (M : FiniteThreeTermModel d0 d1 hd) :
    modelZ d0 d1 hd M ⟶ geometricZ d0 d1 hd :=
  HomologicalComplex.extendMap (finiteModelCochainMap d0 d1 hd M)
    ComplexShape.embeddingUpNat

theorem modelToGeometricZ_quasiIso (M : FiniteThreeTermModel d0 d1 hd) :
    QuasiIso (modelToGeometricZ d0 d1 hd M) := by
  letI := finiteModelCochainMap_quasiIso d0 d1 hd M
  change QuasiIso (HomologicalComplex.extendMap (finiteModelCochainMap d0 d1 hd M)
    ComplexShape.embeddingUpNat)
  infer_instance

theorem modelZ_projective (M : FiniteThreeTermModel d0 d1 hd) (k : ℤ) :
    CategoryTheory.Projective ((modelZ d0 d1 hd M).X k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    apply CategoryTheory.Projective.of_iso
      ((finiteModelCochain d0 d1 hd M).extendXIso ComplexShape.embeddingUpNat
        (i := q) rfl).symm
    rcases q with _ | _ | _ | q
    · change CategoryTheory.Projective (ModuleCat.of R M.P0)
      infer_instance
    · change CategoryTheory.Projective (ModuleCat.of R M.P1)
      infer_instance
    · change CategoryTheory.Projective (ModuleCat.of R M.P2)
      infer_instance
    · exact (isZero_zero (ModuleCat R)).projective
  · exact ((finiteModelCochain d0 d1 hd M).isZero_extend_X
      ComplexShape.embeddingUpNat k (fun q => by change (q : ℤ) ≠ k; omega)).projective

theorem modelZ_isStrictlyLE (M : FiniteThreeTermModel d0 d1 hd) :
    (modelZ d0 d1 hd M).IsStrictlyLE (2 : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  apply ((finiteModelCochain d0 d1 hd M).extendXIso ComplexShape.embeddingUpNat
    (i := q) rfl).isZero_iff.mpr
  rcases q with _ | _ | _ | q
  · omega
  · omega
  · omega
  · exact isZero_zero (ModuleCat R)

theorem modelZ_isKProjective (M : FiniteThreeTermModel d0 d1 hd) :
    (modelZ d0 d1 hd M).IsKProjective := by
  letI := modelZ_isStrictlyLE d0 d1 hd M
  letI (k : ℤ) := modelZ_projective d0 d1 hd M k
  exact CochainComplex.isKProjective_of_projective (modelZ d0 d1 hd M) 2

/-- The original quasi-isomorphisms produce an actual comparison over the
same target; no model-comparison map is input. -/
theorem exists_modelComparison (M N : FiniteThreeTermModel d0 d1 hd) :
    ∃ v : modelZ d0 d1 hd M ⟶ modelZ d0 d1 hd N,
      Nonempty (Homotopy (v ≫ modelToGeometricZ d0 d1 hd N)
        (modelToGeometricZ d0 d1 hd M)) ∧ QuasiIso v := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := modelZ_isKProjective d0 d1 hd M
  letI := modelToGeometricZ_quasiIso d0 d1 hd M
  letI := modelToGeometricZ_quasiIso d0 d1 hd N
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let qe := q.map (modelToGeometricZ d0 d1 hd N)
  have he : Qh.map qe =
      (quotientCompQhIso (ModuleCat R)).hom.app (modelZ d0 d1 hd N) ≫
        Q.map (modelToGeometricZ d0 d1 hd N) ≫
          (quotientCompQhIso (ModuleCat R)).inv.app (geometricZ d0 d1 hd) := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality
      (modelToGeometricZ d0 d1 hd N)
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map qe) := by rw [he]; infer_instance
  obtain ⟨v', hv'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective
    (modelZ d0 d1 hd M) (q.obj (modelZ d0 d1 hd N))).surjective
      (Qh.map (q.map (modelToGeometricZ d0 d1 hd M)) ≫ inv (Qh.map qe))
  obtain ⟨v, rfl⟩ := q.map_surjective v'
  have hv : Qh.map (q.map v) =
      Qh.map (q.map (modelToGeometricZ d0 d1 hd M)) ≫ inv (Qh.map qe) := hv'
  have ht : Homotopy (v ≫ modelToGeometricZ d0 d1 hd N)
      (modelToGeometricZ d0 d1 hd M) := by
    apply HomotopyCategory.homotopyOfEq
    apply (CochainComplex.IsKProjective.Qh_map_bijective
      (modelZ d0 d1 hd M) (q.obj (geometricZ d0 d1 hd))).injective
    simp only [Functor.map_comp]
    change Qh.map (q.map v) ≫ Qh.map qe = Qh.map (q.map (modelToGeometricZ d0 d1 hd M))
    rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  haveI : QuasiIso (v ≫ modelToGeometricZ d0 d1 hd N) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap, ht.homologyMap_eq]
    infer_instance
  exact ⟨v, ⟨ht⟩, quasiIso_of_comp_right v (modelToGeometricZ d0 d1 hd N)⟩

/-- Actual comparisons over the original geometric target are unique up to
homotopy, using the proved projectivity of the finite source. -/
theorem modelComparison_unique (M N : FiniteThreeTermModel d0 d1 hd)
    (v w : modelZ d0 d1 hd M ⟶ modelZ d0 d1 hd N)
    (hv : Homotopy (v ≫ modelToGeometricZ d0 d1 hd N) (modelToGeometricZ d0 d1 hd M))
    (hw : Homotopy (w ≫ modelToGeometricZ d0 d1 hd N) (modelToGeometricZ d0 d1 hd M)) :
    Nonempty (Homotopy v w) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := modelZ_isKProjective d0 d1 hd M
  letI := modelToGeometricZ_quasiIso d0 d1 hd N
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  have he : Qh.map (q.map (modelToGeometricZ d0 d1 hd N)) =
      (quotientCompQhIso (ModuleCat R)).hom.app (modelZ d0 d1 hd N) ≫
        Q.map (modelToGeometricZ d0 d1 hd N) ≫
          (quotientCompQhIso (ModuleCat R)).inv.app (geometricZ d0 d1 hd) := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality
      (modelToGeometricZ d0 d1 hd N)
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map (q.map (modelToGeometricZ d0 d1 hd N))) := by
    rw [he]
    infer_instance
  refine ⟨HomotopyCategory.homotopyOfEq v w ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective
    (modelZ d0 d1 hd M) (q.obj (modelZ d0 d1 hd N))).injective
  apply (cancel_mono (Qh.map (q.map (modelToGeometricZ d0 d1 hd N)))).mp
  have h := (HomotopyCategory.eq_of_homotopy _ _ hv).trans
    (HomotopyCategory.eq_of_homotopy _ _ hw).symm
  simpa only [Functor.map_comp] using congrArg Qh.map h

end ArithCoh.Mumford.SurfaceProjectiveComparison
