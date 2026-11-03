module

public import RequestProject.Mumford.OriginalS6CanonicalCoverLift
public import RequestProject.DRR.MumfordCanonicalDivisorRatio

/-!
# Actual original canonical-divisor ratio from arbitrary omega / omega^2 atlas models

This combines TWO existing, independently geometric maps, without
introducing a new determinant dictionary:

1. `originalOmegaS6AtlasDeterminant` and
   `originalOmegaSquaredS6AtlasDeterminant` carry the determinants
   of arbitrary *original geometric finite projective Cech models*
   to the original S6 `arithmeticLambdaLine`. They inherit the
   genuine signed integral cone normalization, three-cover
   coherence and the original S4 anchor convention.

2. `unitSerreLambdaEquiv` is the constructed, integral,
   trace-normalized map lambda(O) ~ lambda(omega), on those SAME
   original S6 lines. Its inverse turns the omega atlas factor
   into the actual original structure-sheaf determinant.

The resulting `originalOmegaAtlasInverseRatio` is a genuine
O_K-LINEAR equivalence from the two geometric atlas determinant
lines to exactly
  lambda(O) tensor lambda(omega^2)^vee,
not an equality of Picard classes.

Composing it with the already constructed
`DRR.MumfordCanonicalDivisor.originalCanonicalDivisorRatio C E hCanon`
for ONE actual effective canonical Cartier divisor E yields
the ACTUAL original nonacyclic S6 quotient ratio
  Q2^vee tensor Q1
with the full original H1/torsion and the original insertion
normalization. There is no supplied comparison scalar, Mumford
section, or norm-isomorphism.

This is a geometrically assembled endpoint for the CANONICAL-DIVISOR
CROSS-EFFECT, not Mumford-13. Still open: identify the same Q2/Q1
ratio with the intrinsic global norm/Deligne pairing as an
integral map; prove divisor presentation independence; construct the
non-tautological generic Mumford-13 section, its finite orders,
and the original Quillen/Deligne isometry.

SOURCE CANDIDATE. NO Lean compilation, Lake, CI, or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.CriticalPath
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- Build the *exact original inverse Mumford determinant ratio*
from a geometric omega finite model and an independent geometric
omega-squared finite model on arbitrary original affine covers.

Both maps are the existing signed atlas-to-original S6 transports,
and the only structural conversion is the genuine trace-induced
integral Serre equivalence on the original arithmetic S6 line. -/
noncomputable def originalOmegaAtlasInverseRatio
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (LambdaLine p0.lattice p1.lattice ⊗[𝓞 K]
      Module.Dual (𝓞 K) (LambdaLine q0.lattice q1.lattice))
        ≃ₗ[𝓞 K] originalInverseOmegaSquareRatio C :=
  TensorProduct.congr
    ((originalOmegaS6AtlasDeterminant C M p0 p1).trans
      (unitSerreLambdaEquiv C).symm)
    (originalOmegaSquaredS6AtlasDeterminant C N q0 q1).symm.dualMap

/-- The above map is a genuine integral equivalence of the ORIGINAL
determinant modules, not merely after extension to K. -/
theorem originalOmegaAtlasInverseRatio_bijective
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    Function.Bijective (originalOmegaAtlasInverseRatio C M N p0 p1 q0 q1) :=
  (originalOmegaAtlasInverseRatio C M N p0 p1 q0 q1).bijective

variable (E : RelEffCartierDivisor C.f)
  (hCanon : twistDown E.ι (omegaLine C).sheaf ≅
      (unitLine C.toProjectiveFlatRelativeCurve).sheaf)

/-- The actual original canonical-divisor cross-effect, now available
directly on geometric finite models of omega and omega² on
ARBITRARY affine covers. It is an integral map with its S6
normalization from the original projective arithmetic curve. -/
noncomputable def originalOmegaAtlasCanonicalDivisorRatio
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    (LambdaLine p0.lattice p1.lattice ⊗[𝓞 K]
      Module.Dual (𝓞 K) (LambdaLine q0.lattice q1.lattice))
      ≃ₗ[𝓞 K]
    (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
      omegaDivisorQuotient C E) :=
  (originalOmegaAtlasInverseRatio C M N p0 p1 q0 q1).trans
    (originalCanonicalDivisorRatio C E hCanon)

/-- The normalized geometric atlas-to-original S6-to-divisor map
is EXACTLY the composite of those two constructed original maps.
In particular, the original Cartier insertion sign is not replaced
by a freely rescaled generator. -/
theorem originalOmegaAtlasCanonicalDivisorRatio_def
    {U V : FiniteAffineCover C.X}
    (M : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaLine C).sheaf U))
    (N : FiniteProjectiveModel (𝓞 K)
      (cechComplexR (baseHom C.f) (omegaSquaredSheaf C) V))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (q0 : IntegralDeterminantData (𝓞 K) K N.P0)
    (q1 : IntegralDeterminantData (𝓞 K) K N.P1) :
    originalOmegaAtlasCanonicalDivisorRatio C E hCanon M N p0 p1 q0 q1 =
      (originalOmegaAtlasInverseRatio C M N p0 p1 q0 q1).trans
        (originalCanonicalDivisorRatio C E hCanon) := rfl

end ArithCoh.Mumford.OriginalS6Divisor
