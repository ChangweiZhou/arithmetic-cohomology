module

public import RequestProject.Mumford.OriginalS6OmegaDivisorMultiplicationNaturality
public import RequestProject.Mumford.FiniteNormGeometricNaturality

/-!
# Feed the ORIGINAL S6 omega multiplication square to the finite norm producer

The accepted local finite norm naturality endpoint
`FiniteNormSquare.localNormSquareAlongMultiplication_natural`
requires ONE specific input:

    m_old^{-1} ; (u tensor u) = w ; m_new^{-1}.

Unlike the former arbitrary hMult assumption, in this module this
equation is PROVED from `originalOmegaS6FrameChange_multiplication_square`
for the actual original finite-flat Cartier divisor, the two
independently constructed original sheaf-frame presentations of
omega|E, and the actual B-linear chart-section multiplication maps.

This is the orientation that the lower-level native norm producer
consumes. The proof is a mate of the independently proved FORWARD
multiplication diagram; no new norm map, determinant scalar, nor
Mumford comparison is assumed.

To APPLY the local norm theorem, one must still localize the original
finite-flat divisor section modules over each height-one prime,
produce a finite local-free B basis, and match the local exterior
determinant maps to the original global S6 quotient determinant
lattices. The present result is not that descent or the Mumford-13
isomorphism.

Uncompiled source candidate; no Lean/Lake/CI or axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- The exact `hMult` ORIENTATION required by the native finite-norm
naturality endpoint, now deduced from a GENUINE geometric
multiplication diagram on the original divisor's chart sections.
The input `originalOmegaS6FrameChange_multiplication_square`
was itself derived from the actual original sheaf frames. -/
theorem originalOmegaS6FrameChange_norm_hMult :
    (originalOmegaChartMultiplication C E
        (swapOriginalOmegaFrames C a)).symm.trans
      (TensorProduct.congr
        (originalOmegaS6FrameChange C E a)
        (originalOmegaS6FrameChange C E a)) =
    (originalOmegaSquaredS6FrameChange C E a).trans
      (originalOmegaChartMultiplication C E a).symm := by
  let mOld := originalOmegaChartMultiplication C E
    (swapOriginalOmegaFrames C a)
  let mNew := originalOmegaChartMultiplication C E a
  let u := originalOmegaS6FrameChange C E a
  let w := originalOmegaSquaredS6FrameChange C E a
  have h : mOld.trans w =
      (TensorProduct.congr u u).trans mNew :=
    originalOmegaS6FrameChange_multiplication_square C E a
  apply LinearEquiv.ext
  intro t
  apply mNew.injective
  have ht := LinearEquiv.congr_fun h (mOld.symm t)
  change w (mOld (mOld.symm t)) =
      mNew ((TensorProduct.congr u u) (mOld.symm t)) at ht
  simpa only [LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply] using ht.symm

end ArithCoh.Mumford.OriginalS6Divisor
