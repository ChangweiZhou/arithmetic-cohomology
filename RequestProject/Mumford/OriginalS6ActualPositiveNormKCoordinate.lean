module

public import RequestProject.Mumford.OriginalS6ActualPositiveFrameNormalization
public import RequestProject.Mumford.OriginalS6HeightOneFixedReferenceQuadratic

/-!
# Original nonacyclic S6: ACTUAL whole norm map in canonical K-coordinates

This is the missing local comparison square on the REAL original
Cartier divisor E, using the ORIGINAL H0 determinant-ideal lines
Q2/Q1 -> P/B. The local norm is the previously constructed
originalS6HeightOnePositiveNormOnQuotients, not an arbitrary
K-linear scalar or a user-supplied norm.

The original geometric determinant frames are proved to have EXACT
fixed-S6 K-values deltaT, deltaP, deltaB. Combine the original
actual-geometry coefficient-one generator theorem with whole-map
tensor-dual extensionality to obtain, for EVERY z,
    eval_target (Norm_v,a z) =
      rho_v(a) * eval_source z,
where rho_v(a) = deltaP^2 / (deltaT * deltaB).
No conclusion-shaped transport naturality is used.

The next, distinct leaf proves target K-evaluation injectivity
and uses existing H13 rho_v atlas independence to deduce equality
of the entire original localized norm maps.

SOURCE CANDIDATE; no Lean/Lake/Actions or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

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

/-- Exact K-value of the REAL original Q2 normalized integral frame. -/
theorem originalQ2ActualIdealFrame_generatorK :
    ((originalQ2ActualIdealFrame v C E a).symm 1 : K) =
      originalOmegaSquaredQ2LocalScalar v C E a := by
  unfold originalQ2ActualIdealFrame
  change
    (((principalDetFrame (R := S v)
      (originalOmegaSquaredQ2LocalScalar v C E a)
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a))
        (1 : S v) : principalDetLine (R := S v)
          (originalOmegaSquaredQ2LocalScalar v C E a)) : K) =
      originalOmegaSquaredQ2LocalScalar v C E a
  simp [principalDetFrame, LinearEquiv.toSpanNonzeroSingleton_apply]

/-- Exact K-value of the REAL original Q1 normalized integral frame. -/
theorem originalQ1ActualIdealFrame_generatorK :
    ((originalQ1ActualIdealFrame v C E a).symm 1 : K) =
      originalOmegaQ1LocalScalar v C E a := by
  unfold originalQ1ActualIdealFrame
  change
    (((principalDetFrame (R := S v)
      (originalOmegaQ1LocalScalar v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a))
        (1 : S v) : principalDetLine (R := S v)
          (originalOmegaQ1LocalScalar v C E a)) : K) =
      originalOmegaQ1LocalScalar v C E a
  simp [principalDetFrame, LinearEquiv.toSpanNonzeroSingleton_apply]

/-- Exact K-value of the SAME actual original B determinant frame. -/
theorem originalBActualIdealFrame_generatorK :
    ((originalBActualIdealFrame v C E a).symm 1 : K) =
      originalCartierBLocalScalar v C E a := by
  unfold originalBActualIdealFrame
  change
    (((principalDetFrame (R := S v)
      (originalCartierBLocalScalar v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a))
        (1 : S v) : principalDetLine (R := S v)
          (originalCartierBLocalScalar v C E a)) : K) =
      originalCartierBLocalScalar v C E a
  simp [principalDetFrame, LinearEquiv.toSpanNonzeroSingleton_apply]

/-- The original K-coordinate Q1 generator chosen in the actual
whole-line evaluation is exactly the generator of the genuine
original principal frame, not merely an associate of it. -/
theorem originalQ1ActualGenerator_eq_frame :
    originalQ1ActualGenerator v C E a =
      (originalQ1ActualIdealFrame v C E a).symm 1 := by
  apply Subtype.ext
  change originalOmegaQ1LocalScalar v C E a =
    ((originalQ1ActualIdealFrame v C E a).symm 1 : K)
  exact (originalQ1ActualIdealFrame_generatorK v C E a).symm

/-- The same literal generator identity for the original B
determinant on the EXACT same Cartier divisor. -/
theorem originalBActualGenerator_eq_frame :
    originalBActualGenerator v C E a =
      (originalBActualIdealFrame v C E a).symm 1 := by
  apply Subtype.ext
  change originalCartierBLocalScalar v C E a =
    ((originalBActualIdealFrame v C E a).symm 1 : K)
  exact (originalBActualIdealFrame_generatorK v C E a).symm

/-- The complete ORIGINAL S6 positive finite-flat norm map
is multiplication by the DERIVED rho_v(a) in the unchanged
canonical tensor-dual generic K-coordinates. This proves the
equality on ALL source elements, not just on a frame vector.

The only major input is the actual geometric normalized-generator
theorem on the existing original local norm. The remaining H13
atlas argument is separate. -/
theorem originalS6HeightOnePositiveNorm_wholeKCoordinate
    (z : originalQ2Q1PositiveLineAtPrime v C E a) :
    originalS6TargetTensorKCoordinate v C E a
      ((originalS6HeightOnePositiveNormOnQuotients C E a v) z) =
    originalOmegaLocalPositiveNormScalar v C E a *
      originalS6SourceTensorKCoordinate v C E a z := by
  let eT := originalQ2ActualIdealFrame v C E a
  let eP := originalQ1ActualIdealFrame v C E a
  let eB := originalBActualIdealFrame v C E a
  have hT : (eT.symm 1 : K) ≠ 0 := by
    rw [originalQ2ActualIdealFrame_generatorK v C E a]
    exact originalOmegaSquaredQ2LocalScalar_ne_zero v C E a
  have hP : (eP.symm 1 : K) ≠ 0 := by
    rw [originalQ1ActualIdealFrame_generatorK v C E a]
    exact originalOmegaQ1LocalScalar_ne_zero v C E a
  have hB : (eB.symm 1 : K) ≠ 0 := by
    rw [originalBActualIdealFrame_generatorK v C E a]
    exact originalCartierBLocalScalar_ne_zero v C E a
  have h := originalPositiveNorm_whole_KCoordinate_of_generator
    (originalQ2Ideal v C E) (originalQ1Ideal v C E)
    (originalBIdeal v C E) eT eP eB hT hP hB
    (originalS6HeightOnePositiveNormOnQuotients C E a v)
    (originalS6HeightOnePositiveNorm_fixedFrameGenerator v C E a) z
  dsimp only [eT, eP, eB] at h
  rw [originalQ1ActualIdealFrame_generatorK v C E a,
      originalQ2ActualIdealFrame_generatorK v C E a,
      originalBActualIdealFrame_generatorK v C E a] at h
  rw [← originalQ1ActualGenerator_eq_frame v C E a,
      ← originalBActualGenerator_eq_frame v C E a] at h
  simpa only [originalS6TargetTensorKCoordinate,
    originalS6SourceTensorKCoordinate,
    originalOmegaLocalPositiveNormScalar] using h

end ArithCoh.Mumford.OriginalS6Divisor
