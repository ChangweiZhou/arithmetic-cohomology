module

public import RequestProject.Mumford.CurveTensorTotalIso
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.BifunctorFlip

/-! Native tensor braiding and the Koszul total flip, compared with the actual curve tensor square. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open scoped TensorProduct

namespace ArithCoh.Mumford.CurveTensorKoszulSwap

/-- The natural-degree Koszul symmetry, with both differential sign identities proved. -/
instance upNatTotalSymmetry : TotalComplexShapeSymmetry (.up ℕ) (.up ℕ) (.up ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    change (-1 : ℤˣ) ^ (p * q) * 1 =
      (-1 : ℤˣ) ^ q * (-1 : ℤˣ) ^ ((p + 1) * q)
    rw [mul_one, Nat.add_mul, Nat.one_mul, pow_add, mul_left_comm,
      Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change (-1 : ℤˣ) ^ (p * q) * (-1 : ℤˣ) ^ p =
      1 * (-1 : ℤˣ) ^ (p * (q + 1))
    rw [one_mul, Nat.mul_add, Nat.mul_one, pow_add]

instance upNatTotalSymmetrySymmetry :
    TotalComplexShapeSymmetrySymmetry (.up ℕ) (.up ℕ) (.up ℕ) where
  σ_symm p q := by change (-1 : ℤˣ) ^ (q * p) = (-1 : ℤˣ) ^ (p * q); rw [Nat.mul_comm]

@[simp] theorem koszulSign (p q : ℕ) :
    ComplexShape.σ (.up ℕ) (.up ℕ) (.up ℕ) p q = (-1 : ℤˣ) ^ (p * q) := rfl

section Native
universe u
variable {R : Type u} [CommRing R]

abbrev NatComplex := CochainComplex (ModuleCat.{u} R) ℕ
abbrev nativeBicomplex (C D : NatComplex (R := R)) :=
  (((curriedTensor (ModuleCat R)).mapBifunctorHomologicalComplex (.up ℕ) (.up ℕ)).obj C).obj D

/-- The genuine componentwise tensor braiding interchanges the two bicomplex directions. -/
def braidingBicomplex (C D : NatComplex (R := R)) :
    nativeBicomplex C D ⟶ (nativeBicomplex D C).flip :=
  HomologicalComplex₂.homMk
    (fun pq => ((curriedBraidingNatIso (ModuleCat R)).app (C.X pq.1)).hom.app (D.X pq.2))
    (by
      intro p p' q _
      change (β_ (C.X p) (D.X q)).hom ≫ (D.X q ◁ C.d p p') =
        (C.d p p' ▷ D.X q) ≫ (β_ (C.X p') (D.X q)).hom
      exact (braiding_naturality_left (C.d p p') (D.X q)).symm)
    (by
      intro p q q' _
      change (β_ (C.X p) (D.X q)).hom ≫ (D.d q q' ▷ C.X p) =
        (C.X p ◁ D.d q q') ≫ (β_ (C.X p) (D.X q')).hom
      exact (braiding_naturality_right (C.X p) (D.d q q')).symm)

instance braidingBicomplex_isIso (C D : NatComplex (R := R)) :
    IsIso (braidingBicomplex C D) := by
  have : ∀ p : ℕ, IsIso ((braidingBicomplex C D).f p) := by
    intro p
    have : ∀ q : ℕ, IsIso (((braidingBicomplex C D).f p).f q) := by
      intro q
      exact (β_ (C.X p) (D.X q)).isIso_hom
    exact HomologicalComplex.Hom.isIso_of_components _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Native factor interchange: actual braiding first, then the actual signed total flip. -/
def nativeTensorSwapIso (C D : NatComplex (R := R)) :
    HomologicalComplex.tensorObj C D ≅ HomologicalComplex.tensorObj D C :=
  HomologicalComplex₂.total.mapIso (asIso (braidingBicomplex C D)) (.up ℕ) ≪≫
    (nativeBicomplex D C).totalFlipIso (.up ℕ)

/-- The native swap on a genuine total summand has exactly its Koszul sign. -/
@[reassoc] theorem nativeTensorSwap_summand
    (C D : NatComplex (R := R)) (p q n : ℕ) (h : p + q = n) :
    CechTensorTotal.summand C D p q n h ≫ (nativeTensorSwapIso C D).hom.f n =
      ((-1 : ℤˣ) ^ (p * q)) •
        ((β_ (C.X p) (D.X q)).hom ≫ CechTensorTotal.summand D C q p n (by omega)) := by
  change (nativeBicomplex C D).ιTotal (.up ℕ) p q n h ≫
    (HomologicalComplex₂.total.map (braidingBicomplex C D) (.up ℕ)).f n ≫
      ((nativeBicomplex D C).totalFlipIso (.up ℕ)).hom.f n = _
  rw [HomologicalComplex₂.ιTotal_map_assoc _ _ (braidingBicomplex C D) (.up ℕ) p q n h,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom (nativeBicomplex D C) (.up ℕ) q p n h]
  simp only [koszulSign, Nat.mul_comm q p, Linear.comp_units_smul]
  rfl

/-- Tensor braiding naturality survives both totalization and the Koszul signs. -/
@[reassoc] theorem nativeTensorSwap_naturality
    {C D E F : NatComplex (R := R)} (f : C ⟶ E) (g : D ⟶ F) :
    HomologicalComplex.tensorHom f g ≫ (nativeTensorSwapIso E F).hom =
      (nativeTensorSwapIso C D).hom ≫ HomologicalComplex.tensorHom g f := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  simp only [HomologicalComplex.comp_f]
  rw [CechTensorTotal.tensorTotalMap_summand_assoc f g p q n h,
    nativeTensorSwap_summand E F p q n h,
    nativeTensorSwap_summand_assoc C D p q n h]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [CechTensorTotal.tensorTotalMap_summand g f q p n (by omega)]
  simp only [Linear.comp_units_smul, braiding_naturality_assoc]

/-- The independently constructed native factor swaps compose to the identity. -/
theorem nativeTensorSwap_squared (C D : NatComplex (R := R)) :
    (nativeTensorSwapIso C D).hom ≫ (nativeTensorSwapIso D C).hom = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change p + q = n at h
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [nativeTensorSwap_summand_assoc C D p q n h]
  simp only [Linear.units_smul_comp, Category.assoc]
  rw [nativeTensorSwap_summand D C q p n (by omega)]
  simp only [Linear.comp_units_smul, smul_smul,
    Nat.mul_comm q p, Int.units_mul_self, one_smul,
    SymmetricCategory.symmetry_assoc, Category.comp_id]

end Native

section Curve
open CurveTensorComplex CurveTensorTotalIso
variable {R V W : Type} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (d : V →ₗ[R] W)

/-- Each real finite tensor coordinate carries the native Koszul braiding to the original swap. -/
theorem projectSummand_swap (p q n : ℕ) (h : p + q = n) :
    ((-1 : ℤˣ) ^ (p * q)) •
      ((β_ ((curveComplex d).X p) ((curveComplex d).X q)).hom ≫
        projectSummand d n q p (by omega)) =
    projectSummand d n p q h ≫ (tensorSquareCochainSwap d).f n := by
  rcases p with _ | _ | p
  · rcases q with _ | _ | q
    · obtain rfl : n = 0 := by omega
      simp only [projectSummand, Nat.zero_mul, pow_zero, one_smul,
        tensorSquareCochainSwap]
      rfl
    · obtain rfl : n = 1 := by omega
      simp only [projectSummand, Nat.zero_mul, pow_zero, one_smul, tensorSquareCochainSwap]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      rfl
    · exact (component_isZero d 0 (q + 2) (by omega)).eq_of_src _ _
  · rcases q with _ | _ | q
    · obtain rfl : n = 1 := by omega
      simp only [projectSummand, Nat.mul_zero, pow_zero, one_smul, tensorSquareCochainSwap]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      rfl
    · obtain rfl : n = 2 := by omega
      simp only [projectSummand, tensorSquareCochainSwap]
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro x y
      change (-1 : ℤ) • (y ⊗ₜ[R] x) = -(y ⊗ₜ[R] x)
      simp
    · exact (component_isZero d 1 (q + 2) (by omega)).eq_of_src _ _
  · exact (component_isZero d (p + 2) q (by omega)).eq_of_src _ _

/-- The original three-term signed swap is obtained from the independently constructed native swap. -/
@[reassoc] theorem tensorTotalIso_swap :
    (nativeTensorSwapIso (curveComplex d) (curveComplex d)).hom ≫ (tensorTotalIso d).hom =
      (tensorTotalIso d).hom ≫ tensorSquareCochainSwap d := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  change summand d p q n h ≫
      (nativeTensorSwapIso (curveComplex d) (curveComplex d)).hom.f n ≫ totalCoordinate d n =
    summand d p q n h ≫ totalCoordinate d n ≫ (tensorSquareCochainSwap d).f n
  rw [nativeTensorSwap_summand_assoc, Linear.units_smul_comp, Category.assoc,
    summand_totalCoordinate, summand_totalCoordinate_assoc]
  exact projectSummand_swap d p q n h

end Curve
end ArithCoh.Mumford.CurveTensorKoszulSwap
