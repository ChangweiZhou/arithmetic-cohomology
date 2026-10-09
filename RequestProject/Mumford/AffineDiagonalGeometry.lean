module

public import RequestProject.Mumford.DiagonalCotangent
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Actual affine product and diagonal geometry

The actual scheme self-product of `Spec S` over `Spec R` is identified with
`Spec (S tensor_R S)`. Its actual diagonal is a closed immersion whose
global-sections kernel, in these coordinates, is the diagonal ideal used
in the conormal calculation. Factor interchange is the actual pullback
symmetry, identified with the spectrum of tensor interchange.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace ArithCoh.Mumford

universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

abbrev affineStructureMap : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

abbrev affineSelfProduct : Scheme :=
  pullback (affineStructureMap R S) (affineStructureMap R S)

def affineSelfProductCoordinates : affineSelfProduct R S ≅ Spec (CommRingCat.of (S ⊗[R] S)) :=
  pullbackSpecIso R S S

def affineDiagonal : Spec (CommRingCat.of S) ⟶ affineSelfProduct R S :=
  pullback.diagonal (affineStructureMap R S)

theorem affineDiagonal_coordinates :
    affineDiagonal R S = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom) ≫
        (affineSelfProductCoordinates R S).inv :=
  diagonal_SpecMap R S

/-- Closed immersion follows from the actual surjective multiplication map. -/
instance affineDiagonal_isClosedImmersion : IsClosedImmersion (affineDiagonal R S) := by
  rw [affineDiagonal_coordinates]
  letI : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (by
      intro s
      exact ⟨s ⊗ₜ[R] (1 : S), by simp⟩)
  infer_instance

/-- The actual global section map of the diagonal in tensor coordinates. -/
def affineDiagonalSectionMap : CommRingCat.of (S ⊗[R] S) ⟶ CommRingCat.of S :=
  (Scheme.ΓSpecIso (CommRingCat.of (S ⊗[R] S))).inv ≫
    (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom)).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom

theorem affineDiagonalSectionMap_eq :
    affineDiagonalSectionMap R S = CommRingCat.ofHom
      (Algebra.TensorProduct.lmul' R : S ⊗[R] S →ₐ[R] S).toRingHom := by
  simp only [affineDiagonalSectionMap, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-- The conormal calculation's ideal is the actual scheme-map kernel. -/
theorem affineDiagonalSectionMap_kernel :
    RingHom.ker (affineDiagonalSectionMap R S).hom = KaehlerDifferential.ideal R S := by
  rw [affineDiagonalSectionMap_eq]
  rfl

def affineTensorSwapIso : Spec (CommRingCat.of (S ⊗[R] S)) ≅
    Spec (CommRingCat.of (S ⊗[R] S)) where
  hom := Spec.map (CommRingCat.ofHom (diagonalSwap R S).toRingEquiv.toRingHom)
  inv := Spec.map (CommRingCat.ofHom (diagonalSwap R S).toRingEquiv.toRingHom)
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact diagonalSwap_twice R S x
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact diagonalSwap_twice R S x

/-- The swap constructed from the actual affine tensor automorphism. -/
def affineProductSwapCoordinates : affineSelfProduct R S ≅ affineSelfProduct R S :=
  (affineSelfProductCoordinates R S).trans
    ((affineTensorSwapIso R S).trans (affineSelfProductCoordinates R S).symm)

theorem affineProductSwapCoordinates_fst :
    (affineProductSwapCoordinates R S).hom ≫ pullback.fst _ _ = pullback.snd _ _ := by
  change (affineSelfProductCoordinates R S).hom ≫
    (affineTensorSwapIso R S).hom ≫ (affineSelfProductCoordinates R S).inv ≫
      pullback.fst _ _ = _
  dsimp only [affineSelfProductCoordinates, affineTensorSwapIso, affineStructureMap]
  rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
  have h : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      S →+* S ⊗[R] S) ≫
      CommRingCat.ofHom (diagonalSwap R S).toRingEquiv.toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : S →+* S ⊗[R] S) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    rfl
  simp only [AlgHom.toRingHom_eq_coe] at h ⊢
  rw [h, pullbackSpecIso_hom_snd]

theorem affineProductSwapCoordinates_snd :
    (affineProductSwapCoordinates R S).hom ≫ pullback.snd _ _ = pullback.fst _ _ := by
  change (affineSelfProductCoordinates R S).hom ≫
    (affineTensorSwapIso R S).hom ≫ (affineSelfProductCoordinates R S).inv ≫
      pullback.snd _ _ = _
  dsimp only [affineSelfProductCoordinates, affineTensorSwapIso, affineStructureMap]
  rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
  have h : CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
      S →+* S ⊗[R] S) ≫
      CommRingCat.ofHom (diagonalSwap R S).toRingEquiv.toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : S →+* S ⊗[R] S) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    rfl
  simp only [AlgHom.toRingHom_eq_coe] at h ⊢
  rw [h, pullbackSpecIso_hom_fst]

/-- Tensor interchange is precisely the actual geometric factor symmetry. -/
theorem affineProductSwapCoordinates_eq_symmetry :
    affineProductSwapCoordinates R S =
      pullbackSymmetry (affineStructureMap R S) (affineStructureMap R S) := by
  apply Iso.ext
  apply pullback.hom_ext
  · rw [affineProductSwapCoordinates_fst, pullbackSymmetry_hom_comp_fst]
  · rw [affineProductSwapCoordinates_snd, pullbackSymmetry_hom_comp_snd]

end ArithCoh.Mumford
