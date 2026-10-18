module

public import RequestProject.Mumford.OriginalS6MiddleOmegaCanonicalGauge
public import RequestProject.Mumford.OriginalS6MiddleOmegaSquaredCanonicalGauge
public import RequestProject.Mumford.OriginalS6HeightOneCanonicalOuterPositiveNorm
public import RequestProject.Mumford.OriginalS6HeightOneOuterPositiveNormBisection

/-!
# G1.9 — the ACTUAL original height-one positive norm is atlas-independent

The genuine original S6 finite divisor E is held fixed.
Let a,b be TWO ARBITRARY finite affine frame atlases of
the original dualizing sheaf omega_C. We do not assume they
have the same cover or frame trivializations.

H9 already proved the TRUE canonical B_v-multiplication
and positive-norm naturality squares for the two OUTER
refinement arrows
    a -> left(a,b),      b -> right(a,b).

The remaining middle mixed-refinement arrow compares
right(a,b) and left(a,b) on the SAME intersection cover.
The older native original frame-square theorem proves a
real multiplication square for the original gauge B->A,
and this iteration identified BOTH of its coefficient
maps, omega and omega², with the original canonical
Cartier atlas-section arrows — including the original
sheafified tensor-square normalization.

We now construct the ACTUAL intrinsic multiplication
invariance across the full diagram:

   μ_a = μ_left = μ_right = μ_b,

where all μ are the original localized B_v-linear maps
obtained from the SAME intrinsic Cartier omega sheaf
sections (not arbitrary test modules).

The first and last equalities come from the H9 outer
TRUE multiplication squares via the repository's
`originalHeightOneIntrinsicMultiplication_eq_of_outer`.
The middle equality comes from the H5 original
`originalOmegaHeightOne_multiplication_square` after
REPLACING the real frame gauge by the two now-identified
canonical omega and omega² atlas changes.

No desired norm-line equality or scalar is in the
premises of the resulting new theorem.

Finally, the EXISTING H6 producer
`originalHeightOneOuterPositiveNorm_of_intrinsic_eq`
is applied to the DERIVED all-atlas intrinsic equality.
It gives the FULL atlas-independent genuine
R_v-linear positive norm map:

   N_a ; T_(a,b) = S_(a,b) ; N_b,

with ACTUAL exterior determinants, inverse-dual
transport, and original finite Cartier algebra factor.
The source and target maps are exactly those of the
original `OriginalS6HeightOnePositiveAtlasTransportGroupoid`
and hence satisfy three-atlas cocycles.

The remaining G1.9/G1.10 work is to compare this
original local map equality with the FIXED original
S6 integral Q2/Q1 and norm determinant ideal coordinates
under H3/H4 reference basis transports, then prove
global height-one descent to the genuine intrinsic
N_(E/S)(omega|E) line. Mumford-13, vertical orders
and the Quillen/Deligne metric remain separate.

UNCOMPILED SOURCE CANDIDATE. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E
attribute [local instance] Algebra.TensorProduct.rightAlgebra

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

private noncomputable abbrev middle :=
  twoAtlasMixedFrames C a b
private noncomputable abbrev left :=
  twoAtlasLeftAffineFrames C a b
private noncomputable abbrev right :=
  twoAtlasRightAffineFrames C a b

/-- The TRUE SAME-COVER middle original canonical Cartier
multiplication square between the real reversed/forward
mixed intersection frames. Both native gauge maps are
identified with ORIGINAL S6 atlas-section changes:
the omega and omega² arrows cannot carry an extra
independent scalar. -/
theorem originalOmegaMiddleCanonicalHeightOneMultiplication_square :
    (originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C (middle C a b)) v).trans
      (originalOmegaSquaredHeightOneAtlasChange C E
        (swapOriginalOmegaFrames C (middle C a b))
        (middle C a b) v) =
    (TensorProduct.congr
      (originalOmegaHeightOneAtlasChange C E
        (swapOriginalOmegaFrames C (middle C a b))
        (middle C a b) v)
      (originalOmegaHeightOneAtlasChange C E
        (swapOriginalOmegaFrames C (middle C a b))
        (middle C a b) v)).trans
      (originalOmegaLocalizedMultiplication C E
        (middle C a b) v) := by
  let m := middle C a b
  have h := originalOmegaHeightOne_multiplication_square C E m v
  rw [originalOmegaHeightOneMiddleFrameChange_eq_atlas C E m v,
      originalOmegaSquaredHeightOneMiddleFrameChange_eq_atlas C E m v] at h
  exact h

/-- ALL original omega atlases determine the SAME ACTUAL
B_v-localized intrinsic multiplication on sections of the
SAME original restricted dualizing sheaf.

The equality is a CONCLUSION from three independently
constructed actual geometric multiplication squares,
not a supplied "canonical multiplication" parameter. -/
theorem originalOmegaHeightOneIntrinsicMultiplication_allAtlases :
    originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v := by
  let l := left C a b
  let r := right C a b
  let m := middle C a b
  have hLeft := originalHeightOneIntrinsicMultiplication_eq_of_outer
    C E a l v
    (originalOmegaLeftHeightOneCanonicalMultiplication_square
      C E a b v)
  have hRight := originalHeightOneIntrinsicMultiplication_eq_of_outer
    C E b r v
    (originalOmegaRightHeightOneCanonicalMultiplication_square
      C E a b v)
  have hMidRaw :=
    originalHeightOneIntrinsicMultiplication_eq_of_outer
      C E (swapOriginalOmegaFrames C m) m v
      (originalOmegaMiddleCanonicalHeightOneMultiplication_square
        C E a b v)
  have hMiddle :
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E r v =
        originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E l v := by
    change
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas
        C E r v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas
        C E l v at hMidRaw
    exact hMidRaw
  calc
    originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E l v :=
        hLeft
    _ = originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E r v :=
        hMiddle.symm
    _ = originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v :=
        hRight.symm

/-- **G1.9 actual FULL positive local atlas naturality.**
For ANY two original omega atlases a,b and EVERY height-one
arithmetic prime v, the REAL original Cartier finite-norm
R_v-linear map commutes with the genuine intrinsic sheaf
atlas-change transports on BOTH positive determinant ratio
lines, with their correct inverse-dual factors.

It is derived from original Cartier sheaf multiplication and
the existing normalized finite norm square — not by assuming
a canonical norm map or comparing only Picard classes. -/
theorem originalOmegaHeightOnePositiveNorm_allAtlases :
    (originalOmegaLocalPositiveNormExterior C E a v).trans
      (originalHeightOnePositiveTargetAtlasTransport C E a b v) =
    (originalHeightOnePositiveSourceAtlasTransport C E a b v).trans
      (originalOmegaLocalPositiveNormExterior C E b v) := by
  exact originalHeightOneOuterPositiveNorm_of_intrinsic_eq
    C E a b v
    (originalOmegaHeightOneIntrinsicMultiplication_allAtlases C E a b v)

end ArithCoh.Mumford.OriginalS6Divisor
