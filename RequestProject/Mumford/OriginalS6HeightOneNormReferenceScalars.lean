module

public import RequestProject.Mumford.OriginalS6ReferenceCoordinatesCore

public import RequestProject.Mumford.OriginalS6HeightOneReferenceBases
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# The ACTUAL local-to-original S6 determinant normalization scalars

All local bases in this file are already CONSTRUCTED from the actual
finite-flat Cartier divisor E and its original omega charts:
  bB_v, bP_v, bT_v over R_v,
followed by the true field equivalence F_v~=K and the exact
original-S6-H0 generic comparison. There is no supplied
normalization scalar or guessed rank.

The original `IntegralDeterminantData` retains its own index type
Fin(rank).  The locally derived basis has index Fin(rank B_v).
Its equality of rank with the original S6 Fin index is derived
from the actual bases, and one FIXED order-preserving Fin cast
is used for all atlases. The earlier independently chosen
`Basis.indexEquiv` could introduce untracked permutation signs;
this module now eliminates that ambiguity BEFORE taking a determinant.

Define the true normalized scalar in the unchanged original
S6 K-vector space by

  delta(b,p) := determinantScalar
    (b.reindex (b.indexEquiv p.basis)) p.basis (refl K).

The native determinant theorem gives for ALL tuples
  det_(p.basis)(x) = delta(b,p) * det_(b.reindexed)(x),
and, on ALL canonical integral lattices,
  detIdeal_(p.basis) = (delta(b,p)) * detIdeal_(b.reindexed).

Both statements retain the precise nonzero scalar, not a
Picard-class equality.

Specialize to the ACTUAL Q1=det H0(E,omega|E),
Q2=det H0(E,omega²|E), and the ORIGINAL finite algebra
B=Gamma(E,O_E), whose reference determinant data are made by
the existing native `integralDeterminantData` producer.

The precise positive-norm coordinate factor is

   rho_v = delta_P^2 / (delta_T * delta_B).

It is nonzero and satisfies the exact coordinate equality
  (delta_T / delta_P) * rho_v = delta_P / delta_B.
This is the scalar which must appear when the ACTUAL local
norm map, normalized to coefficient 1 in the local P/T/B frames,
is carried to fixed original S6 Q1/Q2/B coordinates.

This derivation does NOT yet prove that the actual positive
norm LINEAR EQUIVALENCE transports via rho_v: that requires
functoriality of the exterior and inverse-dual maps through
the semilinear equivalences, and then global gluing.
It is an explicit G1.8 normalization input, not a new
Mumford-13 map or a canonical global section.

SOURCE-ONLY candidate. No Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR
open ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

/-! The original fixed-reference coordinates are re-exported from
`OriginalS6ReferenceCoordinatesCore`. -/

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The original finite-divisor algebra B has a genuine global
S6-style reference determinant datum. This is the existing
native arbitrary-basis producer applied to the ACTUAL B,
not a new chosen determinant normalization. -/
noncomputable def originalCartierBGlobalDetData :
    IntegralDeterminantData (𝓞 K) K Γ(E.D, ⊤) := by
  haveI : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
    originalCartierAlgebra_finite C E
  exact integralDeterminantData (𝓞 K) K Γ(E.D, ⊤)

/-- The ACTUAL omega S6 Q1 change-of-reference determinant
scalar at this height-one prime. The local basis was
already constructed from geometric omega|E sections. -/
noncomputable def originalOmegaQ1LocalScalar : K :=
  originalLocalReferenceScalar
    (originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne)
    (originalOmegaLocalBasisInS6K v C E a)

/-- Same for Q2 using the actual omega² product-section
basis inherited from original geometric multiplication. -/
noncomputable def originalOmegaSquaredQ2LocalScalar : K :=
  originalLocalReferenceScalar
    (originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C))
    (originalOmegaSquaredLocalBasisInS6K v C E a)

/-- The denominator's ORIGINAL finite-divisor algebra B
determinant scalar, in the SAME local arithmetic coordinates. -/
noncomputable def originalCartierBLocalScalar : K :=
  originalLocalReferenceScalar
    (originalCartierBGlobalDetData C E)
    (originalBLocalBasisInS6K v C E a)

theorem originalOmegaQ1LocalScalar_ne_zero :
    originalOmegaQ1LocalScalar v C E a ≠ 0 :=
  originalLocalReferenceScalar_ne_zero _ _

theorem originalOmegaSquaredQ2LocalScalar_ne_zero :
    originalOmegaSquaredQ2LocalScalar v C E a ≠ 0 :=
  originalLocalReferenceScalar_ne_zero _ _

theorem originalCartierBLocalScalar_ne_zero :
    originalCartierBLocalScalar v C E a ≠ 0 :=
  originalLocalReferenceScalar_ne_zero _ _

/-- Precisely the factor converting the POSITIVE local finite
norm's unit-frame coordinates into the fixed original S6
`Q2 ⊗ Q1^dual` and `Q1 ⊗ det(B)^dual` coordinates. -/
noncomputable def originalOmegaLocalPositiveNormScalar : K :=
  (originalOmegaQ1LocalScalar v C E a) ^ 2 /
    (originalOmegaSquaredQ2LocalScalar v C E a *
      originalCartierBLocalScalar v C E a)

/-- Because all three factors come from genuine K-bases,
the normalized positive-norm coordinate cannot vanish. -/
theorem originalOmegaLocalPositiveNormScalar_ne_zero :
    originalOmegaLocalPositiveNormScalar v C E a ≠ 0 := by
  unfold originalOmegaLocalPositiveNormScalar
  exact div_ne_zero
    (pow_ne_zero 2 (originalOmegaQ1LocalScalar_ne_zero v C E a))
    (mul_ne_zero
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a))

/-- EXACT positive-norm scalar orientation, with the original
Q2/Q1 source and P/B target:
  (delta_T/delta_P) * rho = delta_P/delta_B.
This fixes which way the determinant factor must appear when
the actual local LINEAR norm map is transported. -/
theorem originalOmegaLocalPositiveNormScalar_coordinate :
    (originalOmegaSquaredQ2LocalScalar v C E a *
      (originalOmegaQ1LocalScalar v C E a)⁻¹) *
      originalOmegaLocalPositiveNormScalar v C E a =
    originalOmegaQ1LocalScalar v C E a *
      (originalCartierBLocalScalar v C E a)⁻¹ := by
  have hB := originalCartierBLocalScalar_ne_zero v C E a
  have hP := originalOmegaQ1LocalScalar_ne_zero v C E a
  have hT := originalOmegaSquaredQ2LocalScalar_ne_zero v C E a
  unfold originalOmegaLocalPositiveNormScalar
  field_simp [hB, hP, hT]
  ring

end ArithCoh.Mumford.OriginalS6Divisor
