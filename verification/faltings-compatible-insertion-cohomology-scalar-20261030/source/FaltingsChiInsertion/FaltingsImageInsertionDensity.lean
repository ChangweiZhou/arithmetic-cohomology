import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ComplexPointTwoInsertionCore

/-!
Exact basis formula for the original five-term insertion.

The three scalars are coordinates of the actual three image-row exterior maps.
No comparison scalar or determinant compatibility is an input. In particular,
the last-row factor occurs in the numerator, because the input H1 dual is
composed with that row's forward exterior map.
-/
noncomputable section
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.DRR.InsertionMaps
open ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Faltings.RiemannRochConstruction

section RowCoordinates
variable {A B C : Type*}
  [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
  [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]

/- Coordinate of the original row exterior map in three specified frames. -/
def imageRowDeterminantScalar (P : ExactRow ℂ A B C)
    (a : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A)
    (b : Module.Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (c : Module.Basis (Fin (Module.finrank ℂ C)) ℂ C) : ℂ :=
  detCoordinate b (rowExterior P (detVector a ⊗ₜ[ℂ] detVector c))

/- This is a coordinate calculation, not an assumed row comparison. -/
omit [FiniteDimensional ℂ B] in
theorem imageRowDeterminantScalar_smul (P : ExactRow ℂ A B C)
    (a : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A)
    (b : Module.Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (c : Module.Basis (Fin (Module.finrank ℂ C)) ℂ C) :
    imageRowDeterminantScalar P a b c • detVector b =
      rowExterior P (detVector a ⊗ₜ[ℂ] detVector c) :=
  detVector_reconstruct b _

/- Every actual row scalar is nonzero: both rowExterior and all three
frame-coordinate maps are equivalences. -/
omit [FiniteDimensional ℂ B] in
theorem imageRowDeterminantScalar_ne_zero (P : ExactRow ℂ A B C)
    (a : Module.Basis (Fin (Module.finrank ℂ A)) ℂ A)
    (b : Module.Basis (Fin (Module.finrank ℂ B)) ℂ B)
    (c : Module.Basis (Fin (Module.finrank ℂ C)) ℂ C) :
    imageRowDeterminantScalar P a b c ≠ 0 := by
  intro h
  have hrow : rowExterior P (detVector a ⊗ₜ[ℂ] detVector c) = 0 := by
    rw [← imageRowDeterminantScalar_smul P a b c, h, zero_smul]
  have htensor : detVector a ⊗ₜ[ℂ] detVector c = 0 :=
    (rowExterior P).injective (by simpa only [LinearEquiv.map_zero] using hrow)
  have hone := congrArg
    (fun x => TensorProduct.lid ℂ ℂ
      (TensorProduct.congr (detCoordinate a) (detCoordinate c) x)) htensor
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa only [TensorProduct.congr_tmul, detCoordinate_detVector,
      TensorProduct.lid_tmul, one_smul, LinearEquiv.map_zero] using hone)

end RowCoordinates

section ActualFiveTermCoordinates
variable {A₀ B₀ Q A₁ B₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q)
  (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
  (hf : Function.Injective f) (h₀ : Function.Exact f q)
  (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h)
  (hh : Function.Surjective h)
  (bA₀ : Module.Basis (Fin (Module.finrank ℂ A₀)) ℂ A₀)
  (bB₀ : Module.Basis (Fin (Module.finrank ℂ B₀)) ℂ B₀)
  (bQ : Module.Basis (Fin (Module.finrank ℂ Q)) ℂ Q)
  (bA₁ : Module.Basis (Fin (Module.finrank ℂ A₁)) ℂ A₁)
  (bB₁ : Module.Basis (Fin (Module.finrank ℂ B₁)) ℂ B₁)
  (bU : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range q))) ℂ (LinearMap.range q))
  (bV : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range δ))) ℂ (LinearMap.range δ))

/- Direct generator identity for the original imageFiveTermInsertion, before
division by the nonzero middle-row determinant. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertion_basis_mul :
    imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV •
      imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
        (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ) =
    (imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀ bU *
      imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁) •
        detLineVector bB₀ bB₁ := by
  have hlast :
      (detCoordinate bA₁).toLinearMap.comp
        ((rowExterior (lastImageRow δ h h₁ hh)).toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior (LinearMap.range δ)) (TopExterior B₁)
            (detVector bV))) =
      imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁ •
        (detCoordinate bB₁).toLinearMap := by
    exact (detDual_reconstruct bB₁ _).symm
  have hgen := fiveTermExteriorMap_tmul
    (rowExterior (firstImageRow f q hf h₀))
    (rowExterior (middleImageRow q δ hQ))
    (rowExterior (lastImageRow δ h h₁ hh))
    (detVector bA₀) (detCoordinate bA₁).toLinearMap (detVector bU) (detVector bV)
  rw [← imageRowDeterminantScalar_smul (middleImageRow q δ hQ) bU bQ bV,
    ← imageRowDeterminantScalar_smul (firstImageRow f q hf h₀) bA₀ bB₀ bU,
    hlast, TensorProduct.tmul_smul, LinearEquiv.map_smul, TensorProduct.smul_tmul_smul] at hgen
  exact hgen

/- The direct finite insertion coefficient is first times last divided by
middle. All three coefficients come from the actual image exact rows. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertion_basis :
    imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
      (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ) =
    (imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀ bU *
      imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁ /
      imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV) •
        detLineVector bB₀ bB₁ := by
  have hm := imageRowDeterminantScalar_ne_zero (middleImageRow q δ hQ) bU bQ bV
  have he := imageFiveTermInsertion_basis_mul f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁ bU bV
  calc
    _ = (imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV)⁻¹ •
        (imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV •
          imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
            (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ)) := by
      rw [smul_smul, inv_mul_cancel₀ hm, one_smul]
    _ = _ := by
      rw [he, smul_smul, div_eq_mul_inv, mul_comm]

/- Coordinate form of the same original-map generator theorem. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertion_basis_coordinate :
    detLineCoordinate bB₀ bB₁
      (imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
        (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ)) =
    imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀ bU *
      imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁ /
      imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV := by
  rw [imageFiveTermInsertion_basis f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁ bU bV, LinearEquiv.map_smul, detLineCoordinate_detLineVector,
    smul_eq_mul, mul_one]

/- Absolute determinant of the original insertion in the specified frames. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertion_basis_coordinate_norm :
    ‖detLineCoordinate bB₀ bB₁
      (imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
        (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ))‖ =
    ‖imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀ bU‖ *
      ‖imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁‖ /
      ‖imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV‖ := by
  rw [imageFiveTermInsertion_basis_coordinate f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁ bU bV, norm_div, norm_mul]


/- The concrete image-row coefficient with the two image frames chosen
internally. The five cohomology/quotient frames remain completely arbitrary. -/
def imageFiveTermInsertionScalar : ℂ :=
  imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀
      (Module.finBasis ℂ (LinearMap.range q)) *
    imageRowDeterminantScalar (lastImageRow δ h h₁ hh)
      (Module.finBasis ℂ (LinearMap.range δ)) bA₁ bB₁ /
    imageRowDeterminantScalar (middleImageRow q δ hQ)
      (Module.finBasis ℂ (LinearMap.range q)) bQ
      (Module.finBasis ℂ (LinearMap.range δ))

/- No nonvanishing comparison premise is needed. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertionScalar_ne_zero :
    imageFiveTermInsertionScalar f q δ h hf h₀ hQ h₁ hh
      bA₀ bB₀ bQ bA₁ bB₁ ≠ 0 := by
  exact div_ne_zero
    (mul_ne_zero
      (imageRowDeterminantScalar_ne_zero (firstImageRow f q hf h₀) bA₀ bB₀ _)
      (imageRowDeterminantScalar_ne_zero (lastImageRow δ h h₁ hh) _ bA₁ bB₁))
    (imageRowDeterminantScalar_ne_zero (middleImageRow q δ hQ) _ bQ _)

/- The original insertion, not a replacement equivalence, sends the specified
source generator to its explicit image-row coefficient times the target one. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertion_scalar_generator :
    imageFiveTermInsertion f q δ h hf h₀ hQ h₁ hh
      (detLineVector bA₀ bA₁ ⊗ₜ[ℂ] detVector bQ) =
    imageFiveTermInsertionScalar f q δ h hf h₀ hQ h₁ hh
      bA₀ bB₀ bQ bA₁ bB₁ • detLineVector bB₀ bB₁ :=
  imageFiveTermInsertion_basis f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁
    (Module.finBasis ℂ (LinearMap.range q))
    (Module.finBasis ℂ (LinearMap.range δ))


/- The coefficient is independent of the auxiliary image frames. In
particular these may be complexifications of actual integral image-lattice
frames rather than the internally selected complex finBasis frames. -/
omit [FiniteDimensional ℂ A₁] in
theorem imageFiveTermInsertionScalar_eq_basis :
    imageFiveTermInsertionScalar f q δ h hf h₀ hQ h₁ hh
      bA₀ bB₀ bQ bA₁ bB₁ =
    imageRowDeterminantScalar (firstImageRow f q hf h₀) bA₀ bB₀ bU *
      imageRowDeterminantScalar (lastImageRow δ h h₁ hh) bV bA₁ bB₁ /
      imageRowDeterminantScalar (middleImageRow q δ hQ) bU bQ bV := by
  have he := imageFiveTermInsertion_basis_coordinate f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁ bU bV
  rw [imageFiveTermInsertion_scalar_generator f q δ h hf h₀ hQ h₁ hh
    bA₀ bB₀ bQ bA₁ bB₁, LinearEquiv.map_smul, detLineCoordinate_detLineVector,
    smul_eq_mul, mul_one] at he
  exact he

end ActualFiveTermCoordinates
end ArithCoh.Faltings.RiemannRochConstruction
