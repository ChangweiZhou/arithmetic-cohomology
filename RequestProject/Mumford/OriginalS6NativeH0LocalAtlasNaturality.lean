module

public import RequestProject.Mumford.OriginalS6NativeH0ChartAdapterComparison
public import RequestProject.Mumford.OriginalS6HeightOneH0AlgebraNaturality
public import RequestProject.Mumford.OriginalS6DivisorHeightOneMultiplication

/-!
# H13 — EXACT original S6 localized H0 chart maps are natural under ANY atlas

The H12 geometry produced Rv-localized intrinsic H0-to-Cartier
coefficient maps that commute with arbitrary original omega
atlas changes. Until H13 those were NOT known to be the
SAME maps as the actual S6 determinant producer used in
`originalS6LocalIntegralBasisInK`.

The preceding H13 native comparison proves the ORIGINAL
`quotientH0ToChartSections` from derived cohomology and
native `H0LinearEquiv` is exactly the independently
constructed intrinsic H0-to-Cartier-section map.

Here we substitute this equality into the actual original
`originalOmegaH0ToLocalAlgebraSections` and
`originalOmegaSquaredH0ToLocalAlgebraSections` definitions:
both start from native original quotient H0 adapters,
first scalar extend to the REAL height-one arithmetic DVR
Rv, then apply the genuine algebra-module cancellation
  (Rv⊗_O B)⊗_B P ≅ Rv⊗_O P.

The resulting exact equalities are

  nativeOmegaH0Local(a) = intrinsicOmegaH0Local(a),
  nativeOmega2H0Local(a) = intrinsicOmega2H0Local(a).

Using the already authored H12 intrinsic-local naturality
theorems then yields ACTUAL Rv-LINEAR commutative squares

  nativeOmegaH0Local(a) ; atlasChange(a,b)
     = nativeOmegaH0Local(b),

and similarly for omega² on the very SAME original S6 H0
source. They are not obtained from a norm-map hypothesis.

This is the explicit ORIGINAL S6 localization producer
compatibility needed for the final Fv-to-K semilinear
determinant scalar specialization. The B algebra case is
tautologically fixed by the same original Cartier E.

NO Lean/Lake compilation/CI or axiom audit. Source candidates.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The ACTUAL original S6 quotient/local-coefficient map is
identical to the geometrically intrinsic H0 map — on the
SAME original omega|E cohomology module and Rv-extension,
including both original nested tensor cancellations. -/
theorem originalOmegaNativeH0Local_eq_intrinsic :
    originalOmegaH0ToLocalAlgebraSections C E a v =
      originalOmegaIntrinsicH0ToLocalCoefficients v C E a := by
  unfold originalOmegaH0ToLocalAlgebraSections
    originalOmegaH0ToLocalSections
    originalOmegaIntrinsicH0ToLocalCoefficients
  rw [originalOmegaNativeH0Chart_eq_intrinsic C E a]

/-- The exact analogous identity for the ORIGINAL squared
dualizing sheaf whose H0 determinant is the original S6 Q2. -/
theorem originalOmegaSquaredNativeH0Local_eq_intrinsic :
    originalOmegaSquaredH0ToLocalAlgebraSections C E a v =
      originalOmegaSquaredIntrinsicH0ToLocalCoefficients v C E a := by
  unfold originalOmegaSquaredH0ToLocalAlgebraSections
    originalOmegaSquaredH0ToLocalSections
    originalOmegaSquaredIntrinsicH0ToLocalCoefficients
  rw [originalOmegaSquaredNativeH0Chart_eq_intrinsic C E a]

/-- **Original S6 native omega H0 to genuine Bv-local Cartier
coefficient naturality**, for arbitrary original a,b.
The H0 source and its S6 generic determinant basis are
LITERALLY the same on both sides. -/
theorem originalOmegaNativeH0Local_natural :
    (originalOmegaH0ToLocalAlgebraSections C E a v).trans
      (originalOmegaHeightOneAtlasChange C E a b v) =
        originalOmegaH0ToLocalAlgebraSections C E b v := by
  rw [originalOmegaNativeH0Local_eq_intrinsic v C E a,
    originalOmegaNativeH0Local_eq_intrinsic v C E b]
  exact originalOmegaIntrinsicH0ToLocalCoefficients_natural v C E a b

/-- EXACT original S6 native omega² localized H0 naturality
with the true original sheaf tensor-square frame normalization;
no independent squared coefficient scalar is supplied. -/
theorem originalOmegaSquaredNativeH0Local_natural :
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E a b v) =
        originalOmegaSquaredH0ToLocalAlgebraSections C E b v := by
  rw [originalOmegaSquaredNativeH0Local_eq_intrinsic v C E a,
    originalOmegaSquaredNativeH0Local_eq_intrinsic v C E b]
  exact originalOmegaSquaredIntrinsicH0ToLocalCoefficients_natural v C E a b

end ArithCoh.Mumford.OriginalS6Divisor
