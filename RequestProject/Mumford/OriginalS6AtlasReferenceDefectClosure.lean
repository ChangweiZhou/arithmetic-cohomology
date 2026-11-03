module

public import RequestProject.Mumford.OriginalS6HeightOneFixedReferenceQuadratic
public import RequestProject.Mumford.OriginalS6HeightOneAtlasReferenceDefectCocycle

/-!
# Original S6: kill the actual fixed-reference atlas defect

The source-level H11 defect cocycle is not, by itself, a proof that the
coefficient of the original positive local norm is atlas-independent.
H13 subsequently established the genuinely geometric quadratic
transition in the FIXED original S6 K-bases, including the native
H0/Cartier and semilinear determinant comparison.

This file closes that exact scalar defect: for the SAME original
finite-flat Cartier divisor E and original H0 determinant references,
D_v(a,b) = cP(a,b)^2/(cT(a,b)*cB(a,b)) is literally 1 in K.
It uses the geometric quadratic theorem, not an assumed normalization.

This is deliberately NOT a proof of equality of the FULL original S6
localized positive norm maps. The still-needed map-level comparison
between independent geometric-to-ideal transports, or an equivalent
canonical generic-line evaluation, remains a separate obligation.
Likewise the global norm/Deligne, generic Mumford section/orders and
Quillen metric are not supplied here.

This is a source candidate until a focused Lean/kernel check passes.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

/-- The exact defect of the genuine original S6 finite-flat norm
reference change is one, not merely a unit or a trivial ideal class.
This is a consequence of H13's geometric normalized norm square
and the ordered original K-reference determinant comparisons. -/
theorem originalOmegaPositiveNormAtlasDefect_eq_one :
    originalOmegaPositiveNormAtlasDefect v C E a b = 1 := by
  unfold originalOmegaPositiveNormAtlasDefect
  rw [originalS6AtlasReferenceScalar_square v C E a b]
  exact div_self (mul_ne_zero
    (originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b)
    (originalCartierBAtlasChangeScalar_ne_zero v C E a b))

/-- The existing exact normalized-scalar change-of-atlas identity,
expressed using the original nontrivial defect object itself. -/
theorem originalOmegaLocalPositiveNormScalar_change_eq_defect :
    originalOmegaLocalPositiveNormScalar v C E a =
      originalOmegaLocalPositiveNormScalar v C E b *
        originalOmegaPositiveNormAtlasDefect v C E a b := by
  simpa only [originalOmegaPositiveNormAtlasDefect] using
    originalOmegaLocalPositiveNormScalar_atlasChange v C E a b

end ArithCoh.Mumford.OriginalS6Divisor
