module

public import RequestProject.Mumford.OriginalS6CartierCanonicalOuterMultiplication
public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicMultiplicationLocalization
public import RequestProject.Mumford.OriginalS6HeightOneOuterPositiveNormBisection

/-!
# G1.9: true ORIGINAL a-left and b-right positive finite norms are natural at v

The preceding module closed the ORIGINAL geometric
B=Gamma(E,O_E)-LINEAR multiplication squares on the
canonical sheaf atlas-change arrows for BOTH unrelated
original omega atlases:
  a → left(a,b),    b → right(a,b),

including the ACTUAL original omega² sheaf tensor
normalization, not just squared cocycle classes.

This file passes those proven ORIGINAL B-linear squares
to the ACTUAL finite flat Cartier algebra at every
height-one arithmetic point v:

   R_v = (O_K)_v,
   B_v = R_v tensor_(O_K) Gamma(E,O_E).

The genuine `extendedInsertion_multiplication_square`
takes the two original chart-section multiplication
maps and the actual canonical atlas equivalences to
the precise B_v-linear diagram with the true localized
omega multiplications `originalOmegaLocalizedMultiplication`.

Next apply the repository's existing EXACT bisection
`originalHeightOneIntrinsicMultiplication_eq_of_outer`,
deducing equality of the two actual local intrinsic
multiplications of the SAME original restricted omega
sheaf from that newly proved square, rather than
assuming the desired intrinsic equality.

Finally `originalHeightOneOuterPositiveNorm_of_intrinsic_eq`
consumes that derived equality and proves naturality of
the ACTUAL original B_v positive finite norm

  det(T_v) tensor det(P_v)^dual
       ~= det(P_v) tensor det(B_v)^dual,

on both a-left and b-right. This equality retains
the CONTRAVARIANT inverse-dual transport on the P
factor and the original B_v factor unchanged.

Thus the two genuine original OUTER arrows are handled
as actual R_v-LINEAR NORM maps (not merely multiplication
on chart components, generic scalar ratios or Picard
classes). Their full two-atlas a→b composition still
needs the SAME-COVER middle frame-gauge comparison to
the canonical atlas arrow, followed by G1.8's fixed
original S6 determinant/δ transports and global gluing.

No global norm, Mumford-13 section, finite orders or
Quillen/Deligne metric comparison is asserted.
Uncompiled source candidate; no Lean/Lake/CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.PairingMaps
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- FIRST actual original S6 localized B_v multiplication
square: the canonical a→left(a,b) omega and omega²
atlas-change maps commute with the REAL original
multiplication and its true scalar extension. -/
theorem originalOmegaLeftHeightOneCanonicalMultiplication_square :
    (originalOmegaLocalizedMultiplication C E a v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E a
        (twoAtlasLeftAffineFrames C a b) v) =
    (TensorProduct.congr
      (originalOmegaHeightOneAtlasChange C E a
        (twoAtlasLeftAffineFrames C a b) v)
      (originalOmegaHeightOneAtlasChange C E a
        (twoAtlasLeftAffineFrames C a b) v)).trans
      (originalOmegaLocalizedMultiplication C E
        (twoAtlasLeftAffineFrames C a b) v) := by
  exact extendedInsertion_multiplication_square
    (A := originalBAtPrime C E a v)
    (originalOmegaChartMultiplication C E a)
    (originalOmegaChartMultiplication C E
      (twoAtlasLeftAffineFrames C a b))
    (originalOmegaAtlasSectionChange C E a
      (twoAtlasLeftAffineFrames C a b))
    (originalOmegaSquaredAtlasSectionChange C E a
      (twoAtlasLeftAffineFrames C a b))
    (originalOmegaLeftCanonicalAtlasMultiplication_square C E a b)

/-- SECOND ACTUAL original S6 localized B_v multiplication
square, now for independent b→right(a,b), preserving
the same original Cartier divisor E and its algebra. -/
theorem originalOmegaRightHeightOneCanonicalMultiplication_square :
    (originalOmegaLocalizedMultiplication C E b v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E b
        (twoAtlasRightAffineFrames C a b) v) =
    (TensorProduct.congr
      (originalOmegaHeightOneAtlasChange C E b
        (twoAtlasRightAffineFrames C a b) v)
      (originalOmegaHeightOneAtlasChange C E b
        (twoAtlasRightAffineFrames C a b) v)).trans
      (originalOmegaLocalizedMultiplication C E
        (twoAtlasRightAffineFrames C a b) v) := by
  exact extendedInsertion_multiplication_square
    (A := originalBAtPrime C E b v)
    (originalOmegaChartMultiplication C E b)
    (originalOmegaChartMultiplication C E
      (twoAtlasRightAffineFrames C a b))
    (originalOmegaAtlasSectionChange C E b
      (twoAtlasRightAffineFrames C a b))
    (originalOmegaSquaredAtlasSectionChange C E b
      (twoAtlasRightAffineFrames C a b))
    (originalOmegaRightCanonicalAtlasMultiplication_square C E a b)

/-- The FIRST genuine original S6 positive norm NATURALITY
diagram at every height-one v, with the actual original
Cartier E and BOTH inverse-dual factors. The intrinsic
sheaf multiplication agreement is DERIVED from the newly
proved B_v geometric square; it is not a supplied theorem
hypothesis. -/
theorem originalOmegaLeftHeightOnePositiveNorm_natural :
    (originalOmegaLocalPositiveNormExterior C E a v).trans
      (originalHeightOnePositiveTargetAtlasTransport C E a
        (twoAtlasLeftAffineFrames C a b) v) =
    (originalHeightOnePositiveSourceAtlasTransport C E a
      (twoAtlasLeftAffineFrames C a b) v).trans
      (originalOmegaLocalPositiveNormExterior C E
        (twoAtlasLeftAffineFrames C a b) v) := by
  have hSquare :=
    originalOmegaLeftHeightOneCanonicalMultiplication_square C E a b v
  have hIntrinsic :=
    originalHeightOneIntrinsicMultiplication_eq_of_outer
      C E a (twoAtlasLeftAffineFrames C a b) v hSquare
  exact originalHeightOneOuterPositiveNorm_of_intrinsic_eq
    C E a (twoAtlasLeftAffineFrames C a b) v hIntrinsic

/-- The SECOND genuine original S6 positive norm naturality
diagram for independent b→right(a,b), with the correct
dual determinant functoriality and no comparison-map premise. -/
theorem originalOmegaRightHeightOnePositiveNorm_natural :
    (originalOmegaLocalPositiveNormExterior C E b v).trans
      (originalHeightOnePositiveTargetAtlasTransport C E b
        (twoAtlasRightAffineFrames C a b) v) =
    (originalHeightOnePositiveSourceAtlasTransport C E b
      (twoAtlasRightAffineFrames C a b) v).trans
      (originalOmegaLocalPositiveNormExterior C E
        (twoAtlasRightAffineFrames C a b) v) := by
  have hSquare :=
    originalOmegaRightHeightOneCanonicalMultiplication_square C E a b v
  have hIntrinsic :=
    originalHeightOneIntrinsicMultiplication_eq_of_outer
      C E b (twoAtlasRightAffineFrames C a b) v hSquare
  exact originalHeightOneOuterPositiveNorm_of_intrinsic_eq
    C E b (twoAtlasRightAffineFrames C a b) v hIntrinsic

end ArithCoh.Mumford.OriginalS6Divisor
