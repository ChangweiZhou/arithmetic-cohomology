module

public import RequestProject.Mumford.OriginalS6HeightOneNormSquareNaturality
public import RequestProject.Mumford.FiniteNormPositiveRatioNaturality
public import RequestProject.Mumford.FiniteNormPositiveRatioGenerator

/-!
# G1.9 — the ACTUAL localized original Cartier POSITIVE norm naturality

The repository's native finite norm square works on exterior
determinants `det(T) ⊗ det(B) ≅ det(P) ⊗ det(P)`.
But original Mumford/S6 needs the POSITIVE QUOTIENT MAP
  `det(T) ⊗ (det(P))^dual ≅ det(P) ⊗ (det(B))^dual`.
The previous two new modules respectively proved:
  (1) the true B_v-localized multiplication/norm determinant square
      for original dualizing-sheaf frames, including the mixed
      intersection refinement of independent a,b;
  (2) the full positive ratio naturality theorem, including its
      *contravariant dual* factor, obtained from an actual normalized
      multiplication square, not from a Picard-class assumption.

Here the generic theorem is applied to the same REAL original
Cartier divisor E and height-one algebra B_v. The finite algebra
basis b is the previously derived original B_v-basis; the source
omega B_v-frame e is also derived from the actual line sheaf,
and the product frame is built using the actual original
geometric multiplication m_old. The unit normalization of
this same norm square is the native
`localNormSquareAlongMultiplication_generator`.

The resulting displayed equation is of ACTUAL R_v-LINEAR
positive quotient norm maps, before any abstract Deligne
pairing or global Mumford comparison, with both inverse
dual factors present:

  norm_old ; (det u ⊗ id_(det B)^dual)
    = (det w ⊗ (det u)^(-vee)) ; norm_new.

All maps u,w and m_old/m_new are the actual original
omega/omega² chart-section maps, not chosen line comparators.

The final theorem specializes it to two UNRELATED original
omega atlases via their pairwise-intersection mixed refinement.
It supplies the genuine MIDDLE positive norm square of the
three-arrow atlas factorization. Outer arrow naturality,
triple-overlap coherence, and global descent remain OPEN G1.9.

SOURCE-ONLY candidate; no Lean/Lake/CI/axiom audit.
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

/-- The POSITIVE original local finite norm naturality theorem,
now an equality of ACTUAL R_v-linear quotient/dual-line maps.

The finite algebra R_v-basis is chosen from the original Cartier
geometry; no frame or H0 comparison is supplied as a hypothesis.
This statement is strictly stronger than the exterior norm
square: the second factor changes by the inverse dual of u. -/
theorem originalOmegaHeightOne_positiveNorm_natural :
    let R := originalBaseAtPrime C E a v
    let B := originalBAtPrime C E a v
    let n := Module.finrank R B
    let bB := originalBAtPrime_basis C E a v
    let mOld := originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C a) v
    let mNew := originalOmegaLocalizedMultiplication C E a v
    let u := originalOmegaHeightOneFrameChange C E a v
    let w := originalOmegaSquaredHeightOneFrameChange C E a v
    let U := exteriorMapEquiv n (u.restrictScalars R)
    let W := exteriorMapEquiv n (w.restrictScalars R)
    (localOriginalPositiveNormRatio bB mOld).trans
        (TensorProduct.congr U
          (LinearEquiv.refl R (Module.Dual R (⋀[R]^n B)))) =
      (TensorProduct.congr W U.symm.dualMap).trans
        (localOriginalPositiveNormRatio bB mNew) := by
  let R := originalBaseAtPrime C E a v
  let B := originalBAtPrime C E a v
  haveI : Module.Finite R B := originalBAtPrime_finite C E a v
  haveI : Module.Invertible B
      (originalPOverLocalB C E
        (swapOriginalOmegaFrames C a) v) :=
    originalPOverLocalB_invertible C E
      (swapOriginalOmegaFrames C a) v
  haveI : Module.Invertible B
      (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  let n := Module.finrank R B
  let bB := originalBAtPrime_basis C E a v
  let mOld := originalOmegaLocalizedMultiplication C E
    (swapOriginalOmegaFrames C a) v
  let mNew := originalOmegaLocalizedMultiplication C E a v
  let u := originalOmegaHeightOneFrameChange C E a v
  let w := originalOmegaSquaredHeightOneFrameChange C E a v
  let U := exteriorMapEquiv n (u.restrictScalars R)
  let W := exteriorMapEquiv n (w.restrictScalars R)
  let oldP := originalPOverLocalB C E
    (swapOriginalOmegaFrames C a) v
  let newP := originalPOverLocalB C E a v
  letI : Module.Free B oldP :=
    invertible_free_of_finite_local (R := R) (B := B) oldP
  let e := originalPOverLocalB_frame C E
    (swapOriginalOmegaFrames C a) v
  let bP := frameBasis bB e
  let bT := (frameBasis bB (tensorFrame e e)).map
    (mOld.restrictScalars R)
  letI : Module.Invertible R (⋀[R]^n oldP) :=
    Module.Invertible.congr (detCoordinate bP).symm
  let eNew := originalPOverLocalB_frame C E a v
  letI : Module.Invertible R (⋀[R]^n newP) :=
    Module.Invertible.congr (detCoordinate (frameBasis bB eNew)).symm
  letI : Module.Invertible R (⋀[R]^n B) :=
    Module.Invertible.congr (detCoordinate bB).symm
  have hSquare :
      (localNormSquareAlongMultiplication bB mOld).trans
        (TensorProduct.congr U U) =
      (TensorProduct.congr W
        (LinearEquiv.refl R (⋀[R]^n B))).trans
        (localNormSquareAlongMultiplication bB mNew) := by
    exact originalOmegaHeightOne_normSquare_natural C E a v
  have hGen :
      localNormSquareAlongMultiplication bB mOld
        (detVector bT ⊗ₜ[R] detVector bB) =
      detVector bP ⊗ₜ[R] detVector bP :=
    localNormSquareAlongMultiplication_generator bB mOld e e
  have hPositive := ratioFromNormSquare_natural_of_normalizedFrame
    (localNormSquareAlongMultiplication bB mOld)
    (localNormSquareAlongMultiplication bB mNew)
    W U (LinearEquiv.refl R (⋀[R]^n B))
    hSquare (detCoordinate bT) (detCoordinate bP)
    (detCoordinate bB) (by
      simpa only [detCoordinate_symm_apply, one_smul]
        using hGen)
  simpa only [LinearEquiv.refl_symm, LinearEquiv.dualMap_refl,
    TensorProduct.congr_refl] using hPositive

variable (b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCurveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- The genuine positive QUOTIENT/DUAL norm diagram on the ACTUAL
pairwise intersection refinement of any two original omega atlases,
retaining the nonacyclic S6 divisor and the height-one
arithmetic base. This is the concrete MIDDLE refinement arrow
used by G1.9. -/
theorem originalOmegaTwoAtlasHeightOne_positiveNorm_natural :
    let m := twoAtlasMixedFrames C a b
    let R := originalBaseAtPrime C E m v
    let B := originalBAtPrime C E m v
    let n := Module.finrank R B
    let bB := originalBAtPrime_basis C E m v
    let mOld := originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C m) v
    let mNew := originalOmegaLocalizedMultiplication C E m v
    let u := originalOmegaHeightOneFrameChange C E m v
    let w := originalOmegaSquaredHeightOneFrameChange C E m v
    let U := exteriorMapEquiv n (u.restrictScalars R)
    let W := exteriorMapEquiv n (w.restrictScalars R)
    (localOriginalPositiveNormRatio bB mOld).trans
        (TensorProduct.congr U
          (LinearEquiv.refl R (Module.Dual R (⋀[R]^n B)))) =
      (TensorProduct.congr W U.symm.dualMap).trans
        (localOriginalPositiveNormRatio bB mNew) :=
  originalOmegaHeightOne_positiveNorm_natural C E
    (twoAtlasMixedFrames C a b) v

end ArithCoh.Mumford.OriginalS6Divisor
