import FaltingsRROriginalSerreContraction
import FaltingsRROriginalCochainReversalCoefficient

/-! SOURCE ONLY / UNCOMPILED. The corrected reversed-dual cochain map,
followed by the original cohomology contraction, has precisely the original
H0/full-H1 pairing determinant ratio. The computation preserves the rank
sign until norm and cancels the actual image blocks, not just their ranks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {V0 V1 D0 D1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0] [FiniteDimensional ℂ V0]
  [NormedAddCommGroup V1] [InnerProductSpace ℂ V1] [FiniteDimensional ℂ V1]
  [NormedAddCommGroup D0] [InnerProductSpace ℂ D0] [FiniteDimensional ℂ D0]
  [NormedAddCommGroup D1] [InnerProductSpace ℂ D1] [FiniteDimensional ℂ D1]
  (dP : V0 →ₗ[ℂ] V1) (dD : D0 →ₗ[ℂ] D1)
  {n m p q r : ℕ} (ε : ℕ)
  (a0 : Basis (Fin n) ℂ V0) (a1 : Basis (Fin m) ℂ V1)
  (c0 : Basis (Fin m) ℂ D0) (c1 : Basis (Fin n) ℂ D1)
  (e0 : D0 ≃ₗ[ℂ] Module.Dual ℂ V1)
  (e1 : D1 ≃ₗ[ℂ] Module.Dual ℂ V0)
  (h0 : c0.map e0 = a1.dualBasis) (h1 : c1.map e1 = a0.dualBasis)
  (hadj : ∀ φ x, e1 (dD φ) x = -e0 φ (dP x))
  (pH0 : Basis (Fin p) ℂ (H0 dP)) (pH1 : Basis (Fin q) ℂ (H1 dP))
  (pA : Basis (Fin r) ℂ (A dP)) (pB : Basis (Fin r) ℂ (B dP))
  (dH0 : Basis (Fin q) ℂ (H0 dD)) (dH1 : Basis (Fin p) ℂ (H1 dD))
  (dA0 : Basis (Fin r) ℂ (A dD)) (dB : Basis (Fin r) ℂ (B dD))

include h0 h1 hadj pA pB dA0 dB in
/-- Reversal-dual plus the two EXISTING full-cohomology contractions.
The original negative transpose makes the image determinants cancel. -/
theorem originalSerreDual_cohomology_coefficient_norm :
    ‖topLineCoordinate dH0 (dH1.map (cokernelHarmonicEquiv dD).symm)
      (cohomologyContraction dD
        (originalReferenceCochainReversal ε a0 a1 c0 c1
          ((cohomologyContraction dP).symm
            (topLineVector pH0 (pH1.map (cokernelHarmonicEquiv dP).symm)))))‖ =
    ‖(originalSerreHarmonicPair0 dP dD e1 pH0 dH1).det‖ /
      ‖(originalSerreHarmonicPair1 dP dD e0 pH1 dH0).det‖ := by
  rw [originalTopContraction_transport_coefficient dP dD
    pH0 pH1 pA pB dH0 dH1 dA0 dB,
    norm_mul, norm_mul, norm_inv,
    originalReferenceCochainReversal_coefficient_norm_anyBasis
      ε a0 a1 c0 c1 e0 e1 h0 h1]
  have hcancel := originalSerreAdaptedPairing_cancel dP dD e0 e1 hadj
    pH0 pH1 pA pB dH0 dH1 dA0 dB
  have hP : differentialDeterminant pA pB (dA dP) =
      (LinearMap.toMatrix pA pB (dA dP).toLinearMap).det := by
    rw [differentialDeterminant, Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  have hD : differentialDeterminant dA0 dB (dA dD) =
      (LinearMap.toMatrix dA0 dB (dA dD).toLinearMap).det := by
    rw [differentialDeterminant, Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  rw [hP, hD]
  convert hcancel using 1 <;> ring

end ArithCoh.Faltings.RiemannRochConstruction
