module

public import RequestProject.Mumford.TensorTotalQuasiIso
public import Mathlib.Algebra.Homology.BifunctorFlip
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-! The other tensor factor uses the genuine Koszul total symmetry. No
unsigned permutation of total degrees is substituted for that symmetry. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomologicalComplex

namespace ArithCoh.Mumford.TensorTotalLeftQuasiIso
variable {R : Type} [CommRing R]

abbrev flippedTensorBicomplex (D C : CochainComplex (ModuleCat R) ℤ) :=
  (((curriedTensor (ModuleCat R)).flip.mapBifunctorHomologicalComplex
    (.up ℤ) (.up ℤ)).obj D).obj C

abbrev flippedTensorMap (D : CochainComplex (ModuleCat R) ℤ)
    {C E : CochainComplex (ModuleCat R) ℤ} (h : C ⟶ E) :=
  (((curriedTensor (ModuleCat R)).flip.mapBifunctorHomologicalComplex
    (.up ℤ) (.up ℤ)).obj D).map h

theorem flippedTensorBicomplex_isZero (D C : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (hzero : ∀ p : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero (D.X p))
    (p m : ℤ) (hp : p < 0 ∨ (N : ℤ) < p) :
    IsZero (((flippedTensorBicomplex D C).X p).X m) := by
  change IsZero (C.X m ⊗ D.X p)
  exact (tensorLeft (C.X m)).map_isZero (hzero p hp)

/-- Tensoring the original map on the other side also preserves quasi-isomorphisms. -/
theorem tensorHom_left_quasiIso
    (D : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (hzero : ∀ p : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero (D.X p))
    (hflat : ∀ p : Fin (N + 1), Module.Flat R (D.X (p : ℤ)))
    {C E : CochainComplex (ModuleCat R) ℤ} (h : C ⟶ E) [QuasiIso h] :
    QuasiIso (HomologicalComplex.tensorHom h (𝟙 D)) := by
  have htotal : QuasiIso (HomologicalComplex₂.total.map (flippedTensorMap D h) (.up ℤ)) := by
    apply FiniteBicomplexQuasiIso.totalMap_quasiIso_of_rows
      (flippedTensorMap D h)
      (flippedTensorBicomplex_isZero D C N hzero)
      (flippedTensorBicomplex_isZero D E N hzero)
    intro p
    change QuasiIso (((tensorRight (D.X (p : ℤ))).mapHomologicalComplex (.up ℤ)).map h)
    letI := hflat p
    letI : PreservesFiniteLimits (tensorRight (D.X (p : ℤ))) :=
      preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (D.X (p : ℤ)))
    letI : PreservesFiniteColimits (tensorRight (D.X (p : ℤ))) :=
      preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (D.X (p : ℤ)))
    infer_instance
  have hmap : HomologicalComplex₂.total.map (flippedTensorMap D h) (.up ℤ) =
      mapBifunctorMap (𝟙 D) h (curriedTensor (ModuleCat R)).flip (.up ℤ) := by
    simp [mapBifunctorMap, flippedTensorMap]
  rw [hmap] at htotal
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk
      (mapBifunctorFlipIso C D (curriedTensor (ModuleCat R)) (.up ℤ))
      (mapBifunctorFlipIso E D (curriedTensor (ModuleCat R)) (.up ℤ))
      (mapBifunctorFlipIso_hom_naturality h (𝟙 D)
        (curriedTensor (ModuleCat R)) (.up ℤ)).symm)).1 htotal

end ArithCoh.Mumford.TensorTotalLeftQuasiIso
