module

public import RequestProject.Mumford.OriginalS6HeightOneMultiplicationNaturality
public import RequestProject.Mumford.FiniteNormGeometricNaturality

/-!
# G1.9 — original height-one NORM determinant square on true mixed atlas

The last module localized the ACTUAL original omega-multiplication
diagram (for the genuine Cartesian overlap of two independent
original omega affine atlases a,b) to the actual finite Cartier
B_v = (O_K)_v tensor_(O_K) Gamma(E,O_E).

This file supplies the precise INVERSE `hMult` orientation consumed
by the pre-existing native
  FiniteNormSquare.localNormSquareAlongMultiplication_natural.

The proof obtains `hMult` from the already constructed FORWARD
geometric B_v multiplication square by cancellation with the genuine
B_v-linear equivalences. It is NOT an extra hypothesis about norm
maps, determinant classes or theta scalars.

Then we apply the native positive-sign exterior norm-square naturality
to the actual geometric multiplication, the true B_v-section frame
change u of omega|E and the squared frame change w of omega²|E.
The B_v determinant factor remains unchanged, both P factors change
by u, and the true T factor changes by w.

The final theorem does this on the ACTUAL mixed common refinement
of two unrelated original affine atlases. Thus the crucial middle
cross-atlas geometric norm determinant comparison holds at a real
height-one arithmetic prime as equality of R_v-linear maps.

Still missing G1.9: the positive R_v dual quotient mate of this
square (not just the outer exterior square), the outer a->mixed and
mixed->b multiplication naturality, coherence under triple cover
changes and descent over Spec(O_K). This is NOT global Mumford-13.

SOURCE-ONLY. No Lean/Lake/Actions/kernel or axiom audit.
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

/-- Exact INVERSE-map orientation of the genuine localized
original omega multiplication diagram. Its FORWARD version is
`originalOmegaHeightOne_multiplication_square`, already proved
from original sheaf sections and scalar extension on true tensors.

No `hMult` is supplied as a premise. -/
theorem originalOmegaHeightOne_norm_hMult :
    (originalOmegaLocalizedMultiplication C E
       (swapOriginalOmegaFrames C a) v).symm.trans
       (TensorProduct.congr
         (originalOmegaHeightOneFrameChange C E a v)
         (originalOmegaHeightOneFrameChange C E a v)) =
    (originalOmegaSquaredHeightOneFrameChange C E a v).trans
       (originalOmegaLocalizedMultiplication C E a v).symm := by
  let mOld := originalOmegaLocalizedMultiplication C E
    (swapOriginalOmegaFrames C a) v
  let mNew := originalOmegaLocalizedMultiplication C E a v
  let u := originalOmegaHeightOneFrameChange C E a v
  let w := originalOmegaSquaredHeightOneFrameChange C E a v
  have h : mOld.trans w =
      (TensorProduct.congr u u).trans mNew :=
    originalOmegaHeightOne_multiplication_square C E a v
  apply LinearEquiv.ext
  intro t
  apply mNew.injective
  have ht := LinearEquiv.congr_fun h (mOld.symm t)
  change w (mOld (mOld.symm t)) =
    mNew ((TensorProduct.congr u u) (mOld.symm t)) at ht
  simpa only [LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply] using ht.symm

/-- The native genuine exterior determinant square is natural
under the ACTUAL height-one original omega and omega² chart
changes, with the SAME original local algebra basis on both sides.

The square is an equality of *actual* R_v-linear equivalences:
the source changes by the original w on det(T), the target
changes by the tensor square u on det(P), and det(B_v) is fixed.
No equality of Picard classes is invoked. -/
theorem originalOmegaHeightOne_normSquare_natural :
    let R := originalBaseAtPrime C E a v
    let B := originalBAtPrime C E a v
    let bB := originalBAtPrime_basis C E a v
    let mOld := originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C a) v
    let mNew := originalOmegaLocalizedMultiplication C E a v
    let u := originalOmegaHeightOneFrameChange C E a v
    let w := originalOmegaSquaredHeightOneFrameChange C E a v
    (localNormSquareAlongMultiplication bB mOld).trans
      (targetTransport u u) =
    (outputDeterminantTransport (n := Module.finrank R B) w).trans
      (localNormSquareAlongMultiplication bB mNew) := by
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
  exact localNormSquareAlongMultiplication_natural
    (originalBAtPrime_basis C E a v)
    (originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C a) v)
    (originalOmegaLocalizedMultiplication C E a v)
    (originalOmegaHeightOneFrameChange C E a v)
    (originalOmegaHeightOneFrameChange C E a v)
    (originalOmegaSquaredHeightOneFrameChange C E a v)
    (originalOmegaHeightOne_norm_hMult C E a v)

variable (b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalCurveSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- The ACTUAL localized geometric exterior norm diagram between
the two independently restricted original omega frame systems on
the intersection cover W_(i,j)=a.U_i ∩ b.U_j. The theorem uses
no norm-line or determinant comparison hypothesis and is NOT
limited to a single original atlas's frame swap.

The remaining OUTER refinement naturality is tracked separately
in the living G1.9 gap log. -/
theorem originalOmegaTwoAtlasHeightOne_normSquare_natural :
    let m := twoAtlasMixedFrames C a b
    let R := originalBaseAtPrime C E m v
    let B := originalBAtPrime C E m v
    let bB := originalBAtPrime_basis C E m v
    let mOld := originalOmegaLocalizedMultiplication C E
      (swapOriginalOmegaFrames C m) v
    let mNew := originalOmegaLocalizedMultiplication C E m v
    let u := originalOmegaHeightOneFrameChange C E m v
    let w := originalOmegaSquaredHeightOneFrameChange C E m v
    (localNormSquareAlongMultiplication bB mOld).trans
      (targetTransport u u) =
    (outputDeterminantTransport (n := Module.finrank R B) w).trans
      (localNormSquareAlongMultiplication bB mNew) :=
  originalOmegaHeightOne_normSquare_natural C E
    (twoAtlasMixedFrames C a b) v

end ArithCoh.Mumford.OriginalS6Divisor
