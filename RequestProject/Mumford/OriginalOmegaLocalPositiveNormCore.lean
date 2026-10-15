module

public import RequestProject.Mumford.OriginalOmegaLocalizedMultiplicationCore
public import RequestProject.Mumford.LocalPositiveNormRatioCore

/-! Actual original height-one exterior norm ratio; determinant-ideal attachment and global descent are separate. -/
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

local instance originalNormHeightOnePrime : v.asIdeal.IsPrime := v.isPrime
local instance originalNormCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The actual LOCAL positive norm quotient on the original
Cartier-divisor coefficient sections, now using the REAL
base-changed B_v-linear multiplication m_v and the genuine
finite free algebra basis constructed from original E.

The target is in the correct orientation `T/P -> P/B`.
This is an equivalence of LOCAL EXTERIOR lines; its subsequent
identification with original S6 determinant ideals is separate. -/
noncomputable def originalOmegaLocalPositiveNormExterior :
    let S := originalBaseAtPrime C E a v
    let Bv := originalBAtPrime C E a v
    let Pv := originalPOverLocalB C E a v
    let Tv := originalTOverLocalB C E a v
    ((⋀[S]^(Module.finrank S Bv) Tv) ⊗[S]
      Module.Dual S (⋀[S]^(Module.finrank S Bv) Pv))
       ≃ₗ[S]
    ((⋀[S]^(Module.finrank S Bv) Pv) ⊗[S]
      Module.Dual S (⋀[S]^(Module.finrank S Bv) Bv)) := by
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
    originalBAtPrime_finite C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  exact localOriginalPositiveNormRatio
    (originalBAtPrime_basis C E a v)
    (originalOmegaLocalizedMultiplication C E a v)


end ArithCoh.Mumford.OriginalS6Divisor
