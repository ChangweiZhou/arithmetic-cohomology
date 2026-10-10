module

public import RequestProject.Mumford.CechTensorTotal
public import RequestProject.Mumford.FlatTensorRows
public import RequestProject.Mumford.AtlasCechTotal
public import RequestProject.Mumford.FiniteBicomplexQuasiIso

/-! Tensoring with a genuinely bounded flat complex preserves an actual
quasi-isomorphism. The proof applies the finite filtration to the original
tensor bicomplex, rather than tensoring cohomology groups. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory HomologicalComplex
open scoped TensorProduct

namespace ArithCoh.Mumford.TensorTotalQuasiIso

variable {R : Type} [CommRing R]

abbrev tensorBicomplex (C D : CochainComplex (ModuleCat R) ℤ) :=
  (((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj C).obj D

abbrev tensorBicomplexMapRight (C : CochainComplex (ModuleCat R) ℤ)
    {D E : CochainComplex (ModuleCat R) ℤ} (h : D ⟶ E) :=
  (((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj C).map h

theorem tensorBicomplex_isZero (C D : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (hzero : ∀ p : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero (C.X p))
    (p m : ℤ) (hp : p < 0 ∨ (N : ℤ) < p) :
    IsZero (((tensorBicomplex C D).X p).X m) := by
  change IsZero (C.X p ⊗ D.X m)
  exact (tensorRight (D.X m)).map_isZero (hzero p hp)

theorem tensorBicomplexMapRight_row
    (C : CochainComplex (ModuleCat R) ℤ)
    {D E : CochainComplex (ModuleCat R) ℤ} (h : D ⟶ E) (p : ℤ) :
    (tensorBicomplexMapRight C h).f p =
      ((tensorLeft (C.X p)).mapHomologicalComplex (.up ℤ)).map h := rfl

/-- This is the original tensor map, not a chosen replacement map. -/
theorem totalMap_eq_tensorHom
    (C : CochainComplex (ModuleCat R) ℤ)
    {D E : CochainComplex (ModuleCat R) ℤ} (h : D ⟶ E) :
    HomologicalComplex₂.total.map (tensorBicomplexMapRight C h) (.up ℤ) =
      HomologicalComplex.tensorHom (𝟙 C) h := by
  simp [HomologicalComplex.tensorHom, HomologicalComplex.mapBifunctorMap,
    tensorBicomplexMapRight]

/-- Genuine bounded flat terms, including any torsion in cohomology, suffice. -/
theorem tensorHom_right_quasiIso
    (C : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (hzero : ∀ p : ℤ, p < 0 ∨ (N : ℤ) < p → IsZero (C.X p))
    (hflat : ∀ p : Fin (N + 1), Module.Flat R (C.X (p : ℤ)))
    {D E : CochainComplex (ModuleCat R) ℤ} (h : D ⟶ E) [QuasiIso h] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 C) h) := by
  rw [← totalMap_eq_tensorHom]
  apply FiniteBicomplexQuasiIso.totalMap_quasiIso_of_rows
    (tensorBicomplexMapRight C h)
    (tensorBicomplex_isZero C D N hzero)
    (tensorBicomplex_isZero C E N hzero)
  intro p
  rw [tensorBicomplexMapRight_row]
  letI := hflat p
  infer_instance

open ArithCoh.Curves ArithCoh.SerreLambda AtlasCechTotal

variable {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Flat f] [X.IsSeparated]
  (F : X.Modules) (U : FiniteAffineCover X) [LinearOrder U.ι] [Fintype U.ι]
  (A : LineBundleAtlas F U)

include A in
/-- Extension by zero retains the actual flat section terms. -/
theorem atlasFunctorZ_term_flat (p : ℕ) :
    Module.Flat R (((atlasFunctorZ f U).obj F).X (p : ℤ)) := by
  letI := fullAtlasCechComplex_term_flat f F U A p
  exact Module.Flat.of_linearEquiv
    (((fullAtlasCechComplex f F U).extendXIso ComplexShape.embeddingUpNat rfl).toLinearEquiv)

include A in
/-- Tensoring the actual full atlas complex preserves the original map's
quasi-isomorphism. Flatness and the support bound are both derived geometrically. -/
theorem atlasTensorHom_right_quasiIso
    {D E : CochainComplex (ModuleCat R) ℤ} (h : D ⟶ E) [QuasiIso h] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 ((atlasFunctorZ f U).obj F)) h) := by
  apply tensorHom_right_quasiIso ((atlasFunctorZ f U).obj F) (Fintype.card U.ι)
  · intro p hp
    exact SerreCechTotalCoordinates.extend_isZero ((atlasFunctor f U).obj F)
      (Fintype.card U.ι) (atlasFunctor_term_isZero f U F) p hp
  · intro p
    exact atlasFunctorZ_term_flat f F U A p.val

end ArithCoh.Mumford.TensorTotalQuasiIso
