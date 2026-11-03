module

public import RequestProject.Mumford.OriginalS6HeightOneActualNormConjugacy
public import RequestProject.Mumford.OriginalS6ActualTensorFractionAtlas
public import RequestProject.Mumford.OriginalS6PositiveNormWholeKCoordinate

/-!
# G1.9 ORIGINAL actual norm: normalized fixed-ideal frame generator

Previous local norm sources constructed an honest original Cartier
positive finite-flat norm. The G1.8 theorem
  originalS6HeightOnePositiveNorm_conjugacy
identifies that WHOLE actual local equivalence with the original
principal-determinant-ideal norm, using exactly deltaT,deltaP,deltaB.

Here the real original Q2/Q1 and P/B integral ideals are framed by
their ALREADY-PROVED exact generators via the ORIGINAL
LinearEquiv.ofEq map. The atlas-specific frames are NOT invented
additional normalizations. We show that the genuine original norm
takes the source positive frame tensor to the target positive frame
tensor, with coefficient ONE. This is the missing map-level bridge
from the old G1.8 geometric norm to the new canonical K-evaluation
and its rho_v formula on EVERY tensor.

No extra norm-square, map comparison, local orders or canonical
Mumford section is assumed. This is a source candidate until its
narrow import and theorem pass Lean/axiom checking.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section FrameTransport

variable {R X X' Y Y' : Type*} [CommRing R]
  [AddCommGroup X] [Module R X]
  [AddCommGroup X'] [Module R X']
  [AddCommGroup Y] [Module R Y]
  [AddCommGroup Y'] [Module R Y']

/-- A genuine inverse-dual determinant-frame tensor commutes with
the actual change of the two underlying integral ideal modules.
No source/target NORM naturality premise is needed for this. -/
theorem positiveFrameTensor_transport
    (u : X ≃ₗ[R] X') (w : Y ≃ₗ[R] Y')
    (eX : X' ≃ₗ[R] R) (eY : Y' ≃ₗ[R] R) :
    (TensorProduct.congr u w.symm.dualMap)
      (positiveFrameTensor (u.trans eX) (w.trans eY)) =
        positiveFrameTensor eX eY := by
  simp only [positiveFrameTensor, TensorProduct.congr_tmul]
  congr 1
  · simp only [LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply]
  · apply LinearMap.ext
    intro y
    simp only [LinearEquiv.dualMap_apply, LinearMap.id_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply]

end FrameTransport

section PrincipalFrame

variable {R K : Type*} [CommRing R] [IsDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

/-- In original principal determinant IDEALS, the true
principal positive norm carries its canonically derived source
frame tensor to the canonically derived target frame tensor.
This follows by computation from the ACTUAL principal map
definition, not from a required norm comparison hypothesis. -/
theorem principalPositiveNormMap_frame
    (dT dP dB : K)
    (hT : dT ≠ 0) (hP : dP ≠ 0) (hB : dB ≠ 0) :
    principalPositiveNormMap (R := R) dT dP dB hT hP hB
      (positiveFrameTensor
        (principalDetFrame (R := R) dT hT).symm
        (principalDetFrame (R := R) dP hP).symm) =
      positiveFrameTensor
        (principalDetFrame (R := R) dP hP).symm
        (principalDetFrame (R := R) dB hB).symm := by
  let eT := (principalDetFrame (R := R) dT hT).symm
  let eP := (principalDetFrame (R := R) dP hP).symm
  let eB := (principalDetFrame (R := R) dB hB).symm
  change (positiveTargetCoordinates eP eB).symm
    (positiveSourceCoordinates eT eP
      (positiveFrameTensor eT eP)) =
        positiveFrameTensor eP eB
  rw [positiveSourceCoordinates_frame eT eP]
  rw [← positiveTargetCoordinates_frame eP eB]
  exact LinearEquiv.symm_apply_apply _ _

end PrincipalFrame

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
private abbrev S := Localization.AtPrime v.asIdeal

local instance originalCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The UNCHANGED original Q2 ideal -> normalized rank-one Rv frame,
formed from its literal H0 S6 ideal and exact deltaT generator. -/
noncomputable def originalQ2ActualIdealFrame :
    originalQ2Ideal v C E ≃ₗ[S v] S v :=
  (LinearEquiv.ofEq
    (originalQ2Ideal v C E)
    (principalDetLine (R := S v)
      (originalOmegaSquaredQ2LocalScalar v C E a))
    (originalOmegaSquaredQ2LocalIdeal_generator v C E a)).trans
    (principalDetFrame (R := S v)
      (originalOmegaSquaredQ2LocalScalar v C E a)
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)).symm

/-- Corresponding TRUE original Q1 ideal frame. -/
noncomputable def originalQ1ActualIdealFrame :
    originalQ1Ideal v C E ≃ₗ[S v] S v :=
  (LinearEquiv.ofEq
    (originalQ1Ideal v C E)
    (principalDetLine (R := S v)
      (originalOmegaQ1LocalScalar v C E a))
    (originalOmegaQ1LocalIdeal_generator v C E a)).trans
    (principalDetFrame (R := S v)
      (originalOmegaQ1LocalScalar v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a)).symm

/-- TRUE original finite Cartier B determinant ideal frame. -/
noncomputable def originalBActualIdealFrame :
    originalBIdeal v C E ≃ₗ[S v] S v :=
  (LinearEquiv.ofEq
    (originalBIdeal v C E)
    (principalDetLine (R := S v)
      (originalCartierBLocalScalar v C E a))
    (originalCartierBLocalIdeal_generator v C E a)).trans
    (principalDetFrame (R := S v)
      (originalCartierBLocalScalar v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a)).symm

/-- ACTUAL original fixed S6 normalized positive norm generator.
This is the real positive local norm map on original Q2/Q1 and
P/B, not a separate F supplied as a theorem argument.

All three integral ideal frames above are derived from true
original geometric H0 determinant generators. The proof
transports the generator through the already constructed G1.8
principal normalization, with the required inverse-duals. -/
theorem originalS6HeightOnePositiveNorm_fixedFrameGenerator :
    (originalS6HeightOnePositiveNormOnQuotients C E a v)
      (positiveFrameTensor
        (originalQ2ActualIdealFrame v C E a)
        (originalQ1ActualIdealFrame v C E a)) =
      positiveFrameTensor
        (originalQ1ActualIdealFrame v C E a)
        (originalBActualIdealFrame v C E a) := by
  let dT := originalOmegaSquaredQ2LocalScalar v C E a
  let dP := originalOmegaQ1LocalScalar v C E a
  let dB := originalCartierBLocalScalar v C E a
  let qT := LinearEquiv.ofEq (originalQ2Ideal v C E)
    (principalDetLine (R := S v) dT)
    (originalOmegaSquaredQ2LocalIdeal_generator v C E a)
  let qP := LinearEquiv.ofEq (originalQ1Ideal v C E)
    (principalDetLine (R := S v) dP)
    (originalOmegaQ1LocalIdeal_generator v C E a)
  let qB := LinearEquiv.ofEq (originalBIdeal v C E)
    (principalDetLine (R := S v) dB)
    (originalCartierBLocalIdeal_generator v C E a)
  let eT := (principalDetFrame (R := S v) dT
    (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)).symm
  let eP := (principalDetFrame (R := S v) dP
    (originalOmegaQ1LocalScalar_ne_zero v C E a)).symm
  let eB := (principalDetFrame (R := S v) dB
    (originalCartierBLocalScalar_ne_zero v C E a)).symm
  have hs :
      (originalQ2Q1ToPrincipal C E a v)
        (positiveFrameTensor
          (originalQ2ActualIdealFrame v C E a)
          (originalQ1ActualIdealFrame v C E a)) =
        positiveFrameTensor eT eP := by
    exact positiveFrameTensor_transport qT qP eT eP
  have ht :
      (originalPOverBToPrincipal C E a v)
        (positiveFrameTensor
          (originalQ1ActualIdealFrame v C E a)
          (originalBActualIdealFrame v C E a)) =
        positiveFrameTensor eP eB := by
    exact positiveFrameTensor_transport qP qB eP eB
  have hp :
      principalPositiveNormMap (R := S v) dT dP dB
        (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
        (originalOmegaQ1LocalScalar_ne_zero v C E a)
        (originalCartierBLocalScalar_ne_zero v C E a)
        (positiveFrameTensor eT eP) =
          positiveFrameTensor eP eB :=
    principalPositiveNormMap_frame dT dP dB
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a)
  have hNorm := originalS6HeightOnePositiveNorm_conjugacy C E a v
  apply (originalPOverBToPrincipal C E a v).injective
  calc
    (originalPOverBToPrincipal C E a v)
      ((originalS6HeightOnePositiveNormOnQuotients C E a v)
        (positiveFrameTensor
          (originalQ2ActualIdealFrame v C E a)
          (originalQ1ActualIdealFrame v C E a))) =
      (originalPOverBToPrincipal C E a v)
        ((originalS6HeightOnePrincipalNormOnQuotients C E a v)
          (positiveFrameTensor
            (originalQ2ActualIdealFrame v C E a)
            (originalQ1ActualIdealFrame v C E a))) := by rw [hNorm]
    _ = principalPositiveNormMap (R := S v) dT dP dB
          (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
          (originalOmegaQ1LocalScalar_ne_zero v C E a)
          (originalCartierBLocalScalar_ne_zero v C E a)
          ((originalQ2Q1ToPrincipal C E a v)
            (positiveFrameTensor
              (originalQ2ActualIdealFrame v C E a)
              (originalQ1ActualIdealFrame v C E a))) := by
        simp only [originalS6HeightOnePrincipalNormOnQuotients,
          LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    _ = principalPositiveNormMap (R := S v) dT dP dB
          (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
          (originalOmegaQ1LocalScalar_ne_zero v C E a)
          (originalCartierBLocalScalar_ne_zero v C E a)
          (positiveFrameTensor eT eP) := by rw [hs]
    _ = positiveFrameTensor eP eB := hp
    _ = (originalPOverBToPrincipal C E a v)
          (positiveFrameTensor
            (originalQ1ActualIdealFrame v C E a)
            (originalBActualIdealFrame v C E a)) := ht.symm

end ArithCoh.Mumford.OriginalS6Divisor
