module

public import RequestProject.Mumford.FiniteNormPositiveRatioGenerator
public import RequestProject.Mumford.OriginalS6DivisorHeightOnePositiveNorm
public import RequestProject.Mumford.OriginalS6HeightOneActualReferenceGenerators

/-!
# POSITIVE local norm generator of the ACTUAL original Cartier omega modules

Previously constructed from the ORIGINAL arithmetic LCI curve C,
its original finite-flat effective Cartier divisor E and a
finite affine omega frame atlas a:

   R_v := (O_K)_v,
   B_v := R_v tensor_(O_K) Gamma(E,O_E),
   P'_v := B_v tensor_B Gamma(E,omega|_E),
   T'_v := B_v tensor_B Gamma(E,omega²|_E),

together with the genuine original product-section
multiplication m_v : P'_v tensor_Bv P'_v ~= T'_v.

The height-one modules already include ACTUAL aligned integral
R_v bases b_B,b_P,b_T, where b_T is induced by the SAME
original geometric m_v and tensor-square of the b_P frame.

The preceding module proves that for such a REAL multiplication
the positive quotient norm map
  det(T) tensor det(P)^dual  ~= det(P) tensor det(B)^dual
sends
  detVector b_T tensor detCoordinate(b_P)
to
  detVector b_P tensor detCoordinate(b_B),
with coefficient EXACTLY ONE.

Here we instantiate that theorem for the actual original
height-one Cartier E modules. No abstract norm is supplied;
the map is the already constructed
`originalOmegaLocalPositiveNormExterior`.

Together with the source-level theorems
  originalOmegaQ1LocalIdeal_generator,
  originalOmegaSquaredQ2LocalIdeal_generator,
  originalCartierBLocalIdeal_generator
and the explicit nonzero local coordinate factors
delta_P,delta_T,delta_B, the remaining G1.8 task is
now sharply map-theoretic: construct/verify exterior and
dual transports through the ACTUAL semilinear F_v~=K
generic comparison and show the coefficient-one local
map has the explicit original-K coefficient
  delta_P² / (delta_T delta_B).

The coefficient formula is already derived; its equality with
the transported actual norm linear map is not asserted here.

No global Q2/Q1 norm-line comparison, Mumford-13,
vertical orders or Quillen/Deligne metric is claimed.
Uncompiled source candidate; no Lean/Lake/CI/axiom audit.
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
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- THE original positive finite-flat norm, on the actual Cartier
height-one coefficient modules and their geometric multiplication,
has coefficient ONE on the derived integral determinant frames,
including the *inverse-dual* factor and the B denominator.

This is equality inside the actual original R_v-localized
determinant/dual tensor modules, not merely a Picard relation. -/
theorem originalOmegaHeightOnePositiveNorm_generator :
    let bB := originalBAtPrime_basis C E a v
    let bP := originalPOverLocalB_basis C E a v
    let bT := originalTOverLocalB_basis C E a v
    originalOmegaLocalPositiveNormExterior C E a v
        (detVector bT ⊗ₜ[originalBaseAtPrime C E a v]
          (detCoordinate bP).toLinearMap) =
      detVector bP ⊗ₜ[originalBaseAtPrime C E a v]
        (detCoordinate bB).toLinearMap := by
  haveI : Module.Finite (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v) :=
    originalBAtPrime_finite C E a v
  haveI : Module.Invertible (originalBAtPrime C E a v)
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  let bB := originalBAtPrime_basis C E a v
  let m := originalOmegaLocalizedMultiplication C E a v
  change localOriginalPositiveNormRatio bB m
      (detVector (originalTOverLocalB_basis C E a v) ⊗ₜ[
        originalBaseAtPrime C E a v]
          (detCoordinate (originalPOverLocalB_basis C E a v)).toLinearMap) =
    detVector (originalPOverLocalB_basis C E a v) ⊗ₜ[
      originalBaseAtPrime C E a v]
        (detCoordinate bB).toLinearMap
  simpa only [originalPOverLocalB_basis,
    originalTOverLocalB_basis, originalPOverLocalB_frame] using
      (localOriginalPositiveNormRatio_generator bB m)

end ArithCoh.Mumford.OriginalS6Divisor
