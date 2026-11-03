module

public import RequestProject.Mumford.OriginalOmegaLocalPositiveNormCore

/-! Isolated equality of the actual exterior-norm wrapper with its canonical local ratio. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalNormWrapperBridgePrime : v.asIdeal.IsPrime := v.isPrime
local instance originalNormWrapperBridgeCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- This isolates only the norm-map wrapper conversion. There are no P/T
basis transports, determinant vectors, dual coordinates, or generator proposition. -/
theorem originalOmegaLocalPositiveNormExterior_eq_localRatio :
    letI : Module.Finite (originalBaseAtPrime C E a v)
        (originalBAtPrime C E a v) := originalBAtPrime_finite C E a v
    letI : Module.Invertible (originalBAtPrime C E a v)
        (originalPOverLocalB C E a v) := originalPOverLocalB_invertible C E a v
    originalOmegaLocalPositiveNormExterior C E a v =
      localOriginalPositiveNormRatio
        (R := originalBaseAtPrime C E a v) (B := originalBAtPrime C E a v)
        (P := originalPOverLocalB C E a v) (T := originalTOverLocalB C E a v)
        (originalBAtPrime_basis C E a v)
        (originalOmegaLocalizedMultiplication C E a v) := rfl

end ArithCoh.Mumford.OriginalS6Divisor
