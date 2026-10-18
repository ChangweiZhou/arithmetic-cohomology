module

public import RequestProject.Mumford.OriginalS6HeightOneAtlasReferenceScalarBisection

/-!
# G1.9 H11 — genuine THREE-ATLAS cocycle of original S6 determinant defects

The H11 reference-scalar bisection constructed exact nonzero
transition coefficients cP(a,b), cT(a,b), cB(a,b) between the
ACTUAL local Cartier B/P/T geometric bases measured in the
SAME original global S6 K-reference bases.

This file proves the required 3-atlas relations directly from
the native `determinantScalar_trans`:
  cP(a,c) = cP(b,c)*cP(a,b),
  cT(a,c) = cT(b,c)*cT(a,b),
  cB(a,c) = cB(b,c)*cB(a,b).

The original positive norm scalar defect is a GENUINE
nonzero element of the unchanged number field K:
  D_v(a,b) := cP(a,b)^2 / (cT(a,b)*cB(a,b)).
The three equations force its exact cocycle
  D_v(a,c) = D_v(b,c)*D_v(a,b).

This is the determinant SCALAR compatibility necessary for
choice/atlas descent, rather than mere compatibility of
global fractional ideal SPANS.

The preceding geometric normalized norm square has now
yielded the corresponding quadratic transition relation
on the ACTUAL local exterior frames over R_v.
Still missing is the precise semilinear change-of-basis
comparison between those exterior frame scalars in R_v
and cP,cT,cB in the original fixed S6 generic bases K.
Once this identifies D_v(a,b)=1, the H11 fixed-ideal
map conjugacy consumer can be used. The cocycle alone
DOES NOT prove D_v=1.

Uncompiled source candidate. No Lean/Lake/Actions/axiom audit.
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
  (a b c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

/-- Original S6 Q1 determinant-coordinate change is a TRUE
three-atlas cocycle, with the ordered Fin-reference basis
and all determinant signs retained. -/
theorem originalOmegaQ1AtlasChangeScalar_trans :
    originalOmegaQ1AtlasChangeScalar v C E a c =
      originalOmegaQ1AtlasChangeScalar v C E b c *
        originalOmegaQ1AtlasChangeScalar v C E a b :=
  originalLocalReferenceChangeScalar_trans
    (originalQuotientH0Data C E
      (omegaLine C).sheaf (omegaLine C).rankOne)
    (originalOmegaLocalBasisInS6K v C E a)
    (originalOmegaLocalBasisInS6K v C E b)
    (originalOmegaLocalBasisInS6K v C E c)

/-- The SAME exact three-atlas determinant cocycle for the
original omega² quotient Q2, obtained from the actual
squared geometric coefficient bases. -/
theorem originalOmegaSquaredQ2AtlasChangeScalar_trans :
    originalOmegaSquaredQ2AtlasChangeScalar v C E a c =
      originalOmegaSquaredQ2AtlasChangeScalar v C E b c *
        originalOmegaSquaredQ2AtlasChangeScalar v C E a b :=
  originalLocalReferenceChangeScalar_trans
    (originalQuotientH0Data C E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C))
    (originalOmegaSquaredLocalBasisInS6K v C E a)
    (originalOmegaSquaredLocalBasisInS6K v C E b)
    (originalOmegaSquaredLocalBasisInS6K v C E c)

/-- The real original Cartier B determinant ideal has
the same three-atlas coordinate cocycle, measured in the
fixed original global B determinant reference. -/
theorem originalCartierBAtlasChangeScalar_trans :
    originalCartierBAtlasChangeScalar v C E a c =
      originalCartierBAtlasChangeScalar v C E b c *
        originalCartierBAtlasChangeScalar v C E a b :=
  originalLocalReferenceChangeScalar_trans
    (originalCartierBGlobalDetData C E)
    (originalBLocalBasisInS6K v C E a)
    (originalBLocalBasisInS6K v C E b)
    (originalBLocalBasisInS6K v C E c)

/-- The genuine original S6 positive-norm reference
transition DEFECT, with precisely the correct Q2/Q1 to
P/B orientation. Its value is NOT assumed one. -/
noncomputable def originalOmegaPositiveNormAtlasDefect : K :=
  (originalOmegaQ1AtlasChangeScalar v C E a b)^2 /
    (originalOmegaSquaredQ2AtlasChangeScalar v C E a b *
      originalCartierBAtlasChangeScalar v C E a b)

theorem originalOmegaPositiveNormAtlasDefect_ne_zero :
    originalOmegaPositiveNormAtlasDefect v C E a b ≠ 0 := by
  unfold originalOmegaPositiveNormAtlasDefect
  exact div_ne_zero
    (pow_ne_zero 2 (originalOmegaQ1AtlasChangeScalar_ne_zero v C E a b))
    (mul_ne_zero
      (originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b)
      (originalCartierBAtlasChangeScalar_ne_zero v C E a b))

/-- The positive norm reference defect is a strict cocycle
of the REAL original S6 determinant coordinate changes:

    D(a,c) = D(b,c) * D(a,b).

This is a genuine FIELD equality in the unchanged K,
not just equality in Pic(O_K) or after forgetting a
local frame's sign. -/
theorem originalOmegaPositiveNormAtlasDefect_trans :
    originalOmegaPositiveNormAtlasDefect v C E a c =
      originalOmegaPositiveNormAtlasDefect v C E b c *
        originalOmegaPositiveNormAtlasDefect v C E a b := by
  have hP := originalOmegaQ1AtlasChangeScalar_trans v C E a b c
  have hT := originalOmegaSquaredQ2AtlasChangeScalar_trans v C E a b c
  have hB := originalCartierBAtlasChangeScalar_trans v C E a b c
  have htBC := originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E b c
  have htAB := originalOmegaSquaredQ2AtlasChangeScalar_ne_zero v C E a b
  have hbBC := originalCartierBAtlasChangeScalar_ne_zero v C E b c
  have hbAB := originalCartierBAtlasChangeScalar_ne_zero v C E a b
  unfold originalOmegaPositiveNormAtlasDefect
  rw [hP, hT, hB]
  field_simp [htBC, htAB, hbBC, hbAB]
  ring

end ArithCoh.Mumford.OriginalS6Divisor
