import FaltingsRROriginalSerreAdaptedPairing
import FaltingsRRActualCompatibleExtensionCohomology

/-! SOURCE ONLY / UNCOMPILED. The original cohomology contraction evaluated
in the exact harmonic-first frames used by the negative-transpose block
calculation. Both actual image determinants are retained until they cancel. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open scoped Classical TensorProduct
open Module ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
namespace ArithCoh.Faltings.RiemannRochConstruction

section OneComplex
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (d : V →ₗ[ℂ] W) {p q r : ℕ}
  (a : Basis (Fin p) ℂ (H0 d)) (c : Basis (Fin q) ℂ (H1 d))
  (bA : Basis (Fin r) ℂ (A d)) (bB : Basis (Fin r) ℂ (B d))

/-- Exact contraction of the literal adapted generator, including the
actual differential determinant (not its norm). -/
theorem originalTopContraction_adaptedGenerator :
    cohomologyContraction d
      (topLineVector (originalInsertionAdaptedBasis0 d a bA)
        (originalInsertionAdaptedBasis1 d c bB)) =
    differentialDeterminant bA bB (dA d) •
      topLineVector a (c.map (cokernelHarmonicEquiv d).symm) := by
  let cQ := c.map (cokernelHarmonicEquiv d).symm
  have hc : cQ.map (cokernelHarmonicEquiv d) = c := by
    apply Basis.eq_of_apply_eq
    intro i
    exact (cokernelHarmonicEquiv d).apply_symm_apply _
  rw [cohomologyContraction, contractionInFrames_independent d _ _ _ a cQ bB]
  unfold contractionInFrames contraction
  rw [hc]
  have hdeg : lineDegree (sourceBasis d a bB (sourceRow d).chooseSection)
      (targetBasis d cQ bB (targetRow d).chooseSection) =
      lineDegree (originalInsertionAdaptedBasis0 d a bA)
        (originalInsertionAdaptedBasis1 d c bB) := rfl
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hdeg, topLineVector,
    LinearEquiv.symm_apply_apply]
  rw [cohomologyDeterminantEquiv_basis_independent d a a c c
    (bB.map (dA d).symm) bA bB bB,
    originalInsertion_cohomology_adaptedGenerator, map_smul]
  rfl

/-- Every vector uses the SAME contraction, with the full cokernel. -/
theorem originalTopContraction_coordinates (x : CohomologyLine V W) :
    topLineCoordinate a (c.map (cokernelHarmonicEquiv d).symm)
      (cohomologyContraction d x) =
    differentialDeterminant bA bB (dA d) *
      topLineCoordinate (originalInsertionAdaptedBasis0 d a bA)
        (originalInsertionAdaptedBasis1 d c bB) x := by
  conv_lhs => rw [← topLineVector_spans
    (originalInsertionAdaptedBasis0 d a bA) (originalInsertionAdaptedBasis1 d c bB) x]
  rw [map_smul, originalTopContraction_adaptedGenerator, map_smul, map_smul]
  simp only [topLineCoordinate, topLineVector, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, detLineCoordinate_detLineVector, smul_eq_mul]
  ring

/-- Inverse contraction on the original generator, not merely its norm. -/
theorem originalTopContraction_inverse_generator :
    (cohomologyContraction d).symm
      (topLineVector a (c.map (cokernelHarmonicEquiv d).symm)) =
    (differentialDeterminant bA bB (dA d))⁻¹ •
      topLineVector (originalInsertionAdaptedBasis0 d a bA)
        (originalInsertionAdaptedBasis1 d c bB) := by
  apply (cohomologyContraction d).injective
  rw [LinearEquiv.apply_symm_apply, map_smul,
    originalTopContraction_adaptedGenerator, smul_smul,
    inv_mul_cancel₀ (differentialDeterminant_ne_zero bA bB (dA d)), one_smul]

end OneComplex

section TwoComplexes
variable {V0 V1 D0 D1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0] [FiniteDimensional ℂ V0]
  [NormedAddCommGroup V1] [InnerProductSpace ℂ V1] [FiniteDimensional ℂ V1]
  [NormedAddCommGroup D0] [InnerProductSpace ℂ D0] [FiniteDimensional ℂ D0]
  [NormedAddCommGroup D1] [InnerProductSpace ℂ D1] [FiniteDimensional ℂ D1]
  (dP : V0 →ₗ[ℂ] V1) (dD : D0 →ₗ[ℂ] D1)
  {p q r : ℕ}
  (pH0 : Basis (Fin p) ℂ (H0 dP)) (pH1 : Basis (Fin q) ℂ (H1 dP))
  (pA : Basis (Fin r) ℂ (A dP)) (pB : Basis (Fin r) ℂ (B dP))
  (dH0 : Basis (Fin q) ℂ (H0 dD)) (dH1 : Basis (Fin p) ℂ (H1 dD))
  (dA0 : Basis (Fin r) ℂ (A dD)) (dB : Basis (Fin r) ℂ (B dD))

/-- Literal contraction factor for any actual cochain map. No norm
compatibility premise is used: both factors are computed here. -/
theorem originalTopContraction_transport_coefficient
    (T : CohomologyLine V0 V1 ≃ₗ[ℂ] CohomologyLine D0 D1) :
    topLineCoordinate dH0 (dH1.map (cokernelHarmonicEquiv dD).symm)
      (cohomologyContraction dD (T ((cohomologyContraction dP).symm
        (topLineVector pH0 (pH1.map (cokernelHarmonicEquiv dP).symm))))) =
    differentialDeterminant dA0 dB (dA dD) *
      (differentialDeterminant pA pB (dA dP))⁻¹ *
      topLineCoordinate (originalInsertionAdaptedBasis0 dD dH0 dA0)
        (originalInsertionAdaptedBasis1 dD dH1 dB)
        (T (topLineVector (originalInsertionAdaptedBasis0 dP pH0 pA)
          (originalInsertionAdaptedBasis1 dP pH1 pB))) := by
  rw [originalTopContraction_inverse_generator dP pH0 pH1 pA pB,
    map_smul, originalTopContraction_coordinates dD dH0 dH1 dA0 dB,
    map_smul, smul_eq_mul]
  ring

end TwoComplexes
end ArithCoh.Faltings.RiemannRochConstruction
