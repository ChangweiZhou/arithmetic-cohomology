import RequestProject.FiniteHermitian.CohomologyDeterminant

/-! Internal finite calculation for the original arithmetic insertion square.
The existing cohomologyDeterminantEquiv is evaluated on arbitrary harmonic
adapted bases, rather than replacing its map with a chosen scalar. These are
working proof components, not a theorem of the geometric square or of RR. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh.FiniteHermitian

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {p q r : ℕ} (d : V →ₗ[ℂ] W)
  (bH0 : Module.Basis (Fin p) ℂ (H0 d))
  (bH1 : Module.Basis (Fin q) ℂ (H1 d))
  (bA : Module.Basis (Fin r) ℂ (A d))
  (bB : Module.Basis (Fin r) ℂ (B d))

/-- The original differential's source basis in the existing harmonic-first
cochain decomposition. No orthonormality is imposed on any frame. -/
def originalInsertionAdaptedBasis0 : Module.Basis (Fin (p+r)) ℂ V :=
  (orderedSumBasis bH0 bA).map (harmonicSourceCoordinates d).symm

/-- The degree-one order is exactly H¹ first, boundaries second. -/
def originalInsertionAdaptedBasis1 : Module.Basis (Fin (q+r)) ℂ W :=
  (orderedSumBasis bH1 bB).map (harmonicTargetCoordinates d).symm

/-- Direct evaluation of the existing contraction, for arbitrary bases. -/
theorem originalInsertion_harmonic_adaptedGenerator :
    harmonicDeterminantEquiv d bH0 bH1 bA bB
      (detLineVector (originalInsertionAdaptedBasis0 d bH0 bA)
        (originalInsertionAdaptedBasis1 d bH1 bB)) =
      differentialDeterminant bA bB (dA d) • detLineVector bH0 bH1 := by
  have h0 : (originalInsertionAdaptedBasis0 d bH0 bA).map
      (harmonicSourceCoordinates d) = orderedSumBasis bH0 bA := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (harmonicSourceCoordinates d).apply_symm_apply _
  have h1 : (originalInsertionAdaptedBasis1 d bH1 bB).map
      (harmonicTargetCoordinates d) = orderedSumBasis bH1 bB := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (harmonicTargetCoordinates d).apply_symm_apply _
  simp only [harmonicDeterminantEquiv, LinearEquiv.trans_apply,
    detLineMap_detLineVector, h0, h1,
    detLineSum_detLineVector, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    acyclicTrivialization_apply, acyclicContraction_detLineVector,
    TensorProduct.rid_tmul]

/-- The same actual map on the full cokernel, with the inverse-dual direction
retained. The output degree-one basis consists of original quotient classes. -/
theorem originalInsertion_cohomology_adaptedGenerator :
    cohomologyDeterminantEquiv d bH0 bH1 bA bB
      (detLineVector (originalInsertionAdaptedBasis0 d bH0 bA)
        (originalInsertionAdaptedBasis1 d bH1 bB)) =
      differentialDeterminant bA bB (dA d) •
        detLineVector bH0 (bH1.map (cokernelHarmonicEquiv d).symm) := by
  have h0 : bH0.map (LinearEquiv.refl ℂ (H0 d)) = bH0 := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  simp only [cohomologyDeterminantEquiv, LinearEquiv.trans_apply,
    originalInsertion_harmonic_adaptedGenerator, LinearEquiv.map_smul,
    cohomologyToHarmonicDeterminant, detLineMap_symm,
    detLineMap_detLineVector, LinearEquiv.refl_symm, h0]

/-- Full coordinates on every original cochain determinant vector, not only
its generator. This exposes the exact acyclic determinant rather than a norm. -/
theorem originalInsertion_cohomology_coordinates
    (t : DetLine (p+r) (q+r) V W) :
    cohomologyDeterminantEquiv d bH0 bH1 bA bB t =
      (differentialDeterminant bA bB (dA d) *
        detLineCoordinate (originalInsertionAdaptedBasis0 d bH0 bA)
          (originalInsertionAdaptedBasis1 d bH1 bB) t) •
        detLineVector bH0 (bH1.map (cokernelHarmonicEquiv d).symm) := by
  conv_lhs => rw [← detLineVector_reconstruct
    (originalInsertionAdaptedBasis0 d bH0 bA)
    (originalInsertionAdaptedBasis1 d bH1 bB) t]
  rw [LinearEquiv.map_smul, originalInsertion_cohomology_adaptedGenerator, smul_smul, mul_comm]

end ArithCoh.Faltings.RiemannRochConstruction
