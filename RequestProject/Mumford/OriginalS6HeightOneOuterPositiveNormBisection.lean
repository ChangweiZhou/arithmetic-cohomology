module

public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicMultiplicationLocalization
public import RequestProject.Mumford.OriginalS6HeightOnePositiveAtlasTransportGroupoid
public import RequestProject.Mumford.FiniteNormPositiveRatioNaturality
public import RequestProject.Mumford.FiniteNormGeometricNaturality

/-!
# G1.9 — reduce the full arbitrary-atlas POSITIVE norm square to one
# original geometric intrinsic multiplication equation

Earlier G1.9 produced:
* the real original Bv = (O_K)_v tensor Gamma(E,O_E);
* genuine Bv-linear atlas comparisons u_ab of omega|E sections
  and w_ab of omega²|E sections, induced by the ORIGINAL sheaves;
* an exact Bv-linear chart multiplication m_(a,v) and m_(b,v);
* the actual positive local norm ratio built from those maps;
* the complete geometric positive source/target exterior and
  inverse-dual transports, with triple-atlas cocycle laws.

The previous bisection proved that the whole original
outer multiplication square is equivalent to the equality
of the SAME INTRINSIC original omega-section multiplication
maps mu_(a,v) and mu_(b,v) after localization.

The main result here is a genuine original-Cartier conditional
consumer of exactly THAT missing geometric equality:

  mu_(a,v) = mu_(b,v)
     -> (norm_a ; targetAtlasTransport(a,b)
         = sourceAtlasTransport(a,b) ; norm_b),

where norm_a/b are ACTUAL previously constructed geometric
positive finite-norm linear equivalences, and both transports
include their exact original omega/omega² exterior maps and
forced CONTRAVARIANT inverse dual. There is no freely supplied
norm map or determinant-square commutation hypothesis.

The proof:
1. derives the genuine localized Bv multiplication square
   from equality of the underlying original sheaf maps;
2. obtains the correct inverse hMult;
3. applies native exterior norm-square naturality on real
   projective/invertible coefficient modules;
4. uses the native coefficient-one original geometric
   multiplication frame to invoke the PREVIOUSLY proved full
   positive quotient/dual norm naturality.

This is NOT a proof that mu_(a,v)=mu_(b,v): it is exactly the
remaining sheaf-tensor naturality obligation for outer original
common-refinement arrows. Once that one original geometric
lemma is proved using actual chartTensorIso/refinement maps,
this theorem immediately gives all G1.9 positive norm squares.

Source-level candidate; no Lean/Lake/Actions/axiom audit.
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
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime
local instance originalCoeffAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- The exact inverse-map hMult required by the native exterior
norm-square theorem for two ARBITRARY original omega atlases.

The single hypothesis is the remaining explicit original geometric
intrinsic multiplication equation. The determinant-map diagram
itself is not a hypothesis. -/
theorem originalHeightOneOuterNorm_hMult_of_intrinsic_eq
    (hIntrinsic :
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v) :
    (originalOmegaLocalizedMultiplication C E a v).symm.trans
      (TensorProduct.congr
        (originalOmegaHeightOneAtlasChange C E a b v)
        (originalOmegaHeightOneAtlasChange C E a b v)) =
    (originalOmegaSquaredHeightOneAtlasChange C E a b v).trans
      (originalOmegaLocalizedMultiplication C E b v).symm := by
  let mA := originalOmegaLocalizedMultiplication C E a v
  let mB := originalOmegaLocalizedMultiplication C E b v
  let u := originalOmegaHeightOneAtlasChange C E a b v
  let w := originalOmegaSquaredHeightOneAtlasChange C E a b v
  have h : mA.trans w = (TensorProduct.congr u u).trans mB :=
    originalHeightOneOuterMultiplication_of_intrinsic_eq
      C E a b v hIntrinsic
  apply LinearEquiv.ext
  intro z
  apply mB.injective
  have hz := LinearEquiv.congr_fun h (mA.symm z)
  change w (mA (mA.symm z)) =
    mB ((TensorProduct.congr u u) (mA.symm z)) at hz
  simpa only [LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply] using hz.symm

/-- The actual original height-one exterior determinant square
is natural between arbitrary omega atlases, from the ONE
specific geometric sheaf-tensor coherence obligation, not
from a freely supplied determinant-square hypothesis. -/
theorem originalHeightOneOuterNormSquare_of_intrinsic_eq
    (hIntrinsic :
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v) :
    let R := originalBaseAtPrime C E a v
    let B := originalBAtPrime C E a v
    let n := Module.finrank R B
    let ba := originalBAtPrime_basis C E a v
    let ua := originalOmegaHeightOneAtlasChange C E a b v
    let wa := originalOmegaSquaredHeightOneAtlasChange C E a b v
    let U := exteriorMapEquiv n (ua.restrictScalars R)
    let W := exteriorMapEquiv n (wa.restrictScalars R)
    (localNormSquareAlongMultiplication ba
      (originalOmegaLocalizedMultiplication C E a v)).trans
      (TensorProduct.congr U U) =
    (TensorProduct.congr W (LinearEquiv.refl R (⋀[R]^n B))).trans
      (localNormSquareAlongMultiplication ba
        (originalOmegaLocalizedMultiplication C E b v)) := by
  let R := originalBaseAtPrime C E a v
  let B := originalBAtPrime C E a v
  haveI : Module.Finite R B := originalBAtPrime_finite C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E b v) :=
    originalPOverLocalB_invertible C E b v
  exact localNormSquareAlongMultiplication_natural
    (originalBAtPrime_basis C E a v)
    (originalOmegaLocalizedMultiplication C E a v)
    (originalOmegaLocalizedMultiplication C E b v)
    (originalOmegaHeightOneAtlasChange C E a b v)
    (originalOmegaHeightOneAtlasChange C E a b v)
    (originalOmegaSquaredHeightOneAtlasChange C E a b v)
    (originalHeightOneOuterNorm_hMult_of_intrinsic_eq
      C E a b v hIntrinsic)

/-- G1.9 conditional OUTER POSITIVE quotient/dual map square for
two arbitrary original omega atlases. The left and right sides
are the PRE-EXISTING true localized geometric positive norm maps
and the genuine original atlas determinant transports.

Only the precise remaining original intrinsic sheaf-tensor
multiplication naturality is supplied. The positive norm square
is DERIVED with its contravariant dual and finite B factor.

After the independent original geometric equality mu_a=mu_b is
proved, this is the actual consumer to assemble the full a->b
atlas independence and then height-one norm gluing. -/
theorem originalHeightOneOuterPositiveNorm_of_intrinsic_eq
    (hIntrinsic :
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E a v =
      originalHeightOneIntrinsicOmegaMultiplicationByAtlas C E b v) :
    (originalOmegaLocalPositiveNormExterior C E a v).trans
      (originalHeightOnePositiveTargetAtlasTransport C E a b v) =
    (originalHeightOnePositiveSourceAtlasTransport C E a b v).trans
      (originalOmegaLocalPositiveNormExterior C E b v) := by
  let R := originalBaseAtPrime C E a v
  let B := originalBAtPrime C E a v
  haveI : Module.Finite R B := originalBAtPrime_finite C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E b v) :=
    originalPOverLocalB_invertible C E b v
  let n := Module.finrank R B
  let ba := originalBAtPrime_basis C E a v
  let mA := originalOmegaLocalizedMultiplication C E a v
  let mB := originalOmegaLocalizedMultiplication C E b v
  let u := originalOmegaHeightOneAtlasChange C E a b v
  let w := originalOmegaSquaredHeightOneAtlasChange C E a b v
  let U := exteriorMapEquiv n (u.restrictScalars R)
  let W := exteriorMapEquiv n (w.restrictScalars R)
  let P := originalPOverLocalB C E a v
  letI : Module.Free B P :=
    invertible_free_of_finite_local (R := R) (B := B) P
  let e := originalPOverLocalB_frame C E a v
  let bP := frameBasis ba e
  let bT := (frameBasis ba (tensorFrame e e)).map
    (mA.restrictScalars R)
  letI : Module.Invertible R (⋀[R]^n P) :=
    Module.Invertible.congr (detCoordinate bP).symm
  letI : Module.Invertible R
      (⋀[R]^n (originalPOverLocalB C E b v)) :=
    Module.Invertible.congr
      (detCoordinate
        (frameBasis ba (originalPOverLocalB_frame C E b v)))
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate ba).symm
  have hSquare :=
    originalHeightOneOuterNormSquare_of_intrinsic_eq
      C E a b v hIntrinsic
  have hGen :
      localNormSquareAlongMultiplication ba mA
        (detVector bT ⊗ₜ[R] detVector ba) =
      detVector bP ⊗ₜ[R] detVector bP :=
    localNormSquareAlongMultiplication_generator ba mA e e
  have hPositive := ratioFromNormSquare_natural_of_normalizedFrame
    (localNormSquareAlongMultiplication ba mA)
    (localNormSquareAlongMultiplication ba mB)
    W U (LinearEquiv.refl R (⋀[R]^n B))
    hSquare (detCoordinate bT) (detCoordinate bP)
    (detCoordinate ba)
    (by simpa only [detCoordinate_symm_apply, one_smul] using hGen)
  simpa only [originalHeightOnePositiveSourceAtlasTransport,
    originalHeightOnePositiveTargetAtlasTransport,
    LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
    TensorProduct.congr_refl] using hPositive

end ArithCoh.Mumford.OriginalS6Divisor
