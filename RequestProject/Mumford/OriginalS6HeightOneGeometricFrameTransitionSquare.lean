module

public import RequestProject.Mumford.FiniteNormSquareFrameTransitionScalar
public import RequestProject.Mumford.OriginalS6HeightOneFullAtlasPositiveNorm
public import RequestProject.Mumford.OriginalS6DivisorHeightOnePositiveNorm

/-!
# G1.9 H11 — quadratic determinant transition for the ACTUAL original Cartier norm

The previous module proves, without an asserted scalar identity,
that EVERY commuting normalized finite-norm square of free
rank-one determinant lines forces
       cT * cB = cP²
for the GENUINE R-linear frame changes on det(T), det(B), det(P).

This file attaches that theorem to the ACTUAL original
finite-flat Cartier divisor E of the original LCI arithmetic
curve C at each height-one prime v of O_K, and for ANY
two genuine omega atlases a,b.

The original geometric ingredients are all pre-existing:
* the original finite algebra B_v;
* the true P'_v = Gamma(E,omega|E) and T'_v = Gamma(E,omega²|E);
* `originalOmegaLocalizedMultiplication` on their actual B_v-modules;
* the true `originalOmegaHeightOneAtlasChange` and squared analogue;
* `originalHeightOneOuterNormSquare_of_intrinsic_eq`, applied to
  the H10-proved original intrinsic multiplication equality;
* the ACTUAL normalized determinant frames
  `detCoordinate (original{B,P,T}...basis)`, and
  `localNormSquareAlongMultiplication_generator`.

No extra norm-square hypothesis is supplied. The only technical
detail is that the native norm square is independent of the
B_v-integral basis: the old and new geometric generator identities
may use the two independently constructed B_v-bases, but
`localNormSquareAlongMultiplication_basis_independent` identifies
both normalized maps.

Thus the theorem states the exact equality in the ACTUAL R_v
of the geometric exterior determinant transitions:

     cT_geom(a,b) * cB_geom(a,b) = cP_geom(a,b)^2.

The remaining H11 arithmetic transport bridge is to show these
geometric exterior transition scalars, embedded into the original
number field K, agree with the reference transition scalars
`originalOmegaSquaredQ2AtlasChangeScalar`,
`originalCartierBAtlasChangeScalar`,
`originalOmegaQ1AtlasChangeScalar`, computed from the unchanged
original S6 determinant reference bases. That bridge must use
`originalS6LocalIntegralBasisInK`, fixed H0 equivalences
and `determinantScalar_mul_det`; it is NOT assumed here.

No global Deligne norm or Mumford/Quillen theorem is claimed.
Uncompiled source candidate, no Lean/Lake/CI/axiom audit.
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

/-- **G1.9 true geometric frame-unit equation**, derived from
the genuine original localized Cartier multiplication square.
No cT/cP/cB equality is passed as a hypothesis. -/
theorem originalOmegaHeightOneGeometricFrameTransition_square :
    let R := originalBaseAtPrime C E a v
    let B := originalBAtPrime C E a v
    let n := Module.finrank R B
    let u := exteriorMapEquiv n
      ((originalOmegaHeightOneAtlasChange C E a b v).restrictScalars R)
    let w := exteriorMapEquiv n
      ((originalOmegaSquaredHeightOneAtlasChange C E a b v).restrictScalars R)
    frameTransitionScalar
        (detCoordinate (originalTOverLocalB_basis C E a v))
        (detCoordinate (originalTOverLocalB_basis C E b v)) w *
      frameTransitionScalar
        (detCoordinate (originalBAtPrime_basis C E a v))
        (detCoordinate (originalBAtPrime_basis C E b v))
        (LinearEquiv.refl R (⋀[R]^n B)) =
    (frameTransitionScalar
      (detCoordinate (originalPOverLocalB_basis C E a v))
      (detCoordinate (originalPOverLocalB_basis C E b v)) u)^2 := by
  let R := originalBaseAtPrime C E a v
  let B := originalBAtPrime C E a v
  haveI : Module.Finite R B := originalBAtPrime_finite C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E a v) :=
    originalPOverLocalB_invertible C E a v
  haveI : Module.Invertible B (originalPOverLocalB C E b v) :=
    originalPOverLocalB_invertible C E b v
  let n := Module.finrank R B
  let ba := originalBAtPrime_basis C E a v
  let bb := originalBAtPrime_basis C E b v
  let pa := originalPOverLocalB_basis C E a v
  let pb := originalPOverLocalB_basis C E b v
  let ta := originalTOverLocalB_basis C E a v
  let tb := originalTOverLocalB_basis C E b v
  let ma := originalOmegaLocalizedMultiplication C E a v
  let mb := originalOmegaLocalizedMultiplication C E b v
  let u := exteriorMapEquiv n
    ((originalOmegaHeightOneAtlasChange C E a b v).restrictScalars R)
  let w := exteriorMapEquiv n
    ((originalOmegaSquaredHeightOneAtlasChange C E a b v).restrictScalars R)
  have hSquare := originalHeightOneOuterNormSquare_of_intrinsic_eq
    C E a b v
    (originalOmegaHeightOneIntrinsicMultiplication_allAtlases
      C E a b v)
  have hBasisIndep :
      localNormSquareAlongMultiplication bb mb =
        localNormSquareAlongMultiplication ba mb :=
    localNormSquareAlongMultiplication_basis_independent ba bb mb
  have hSquare' :
      (localNormSquareAlongMultiplication ba ma).trans
        (TensorProduct.congr u u) =
      (TensorProduct.congr w
        (LinearEquiv.refl R (⋀[R]^n B))).trans
        (localNormSquareAlongMultiplication bb mb) := by
    simpa only [hBasisIndep] using hSquare
  have hOld :
      localNormSquareAlongMultiplication ba ma
        ((detCoordinate ta).symm 1 ⊗ₜ[R]
          (detCoordinate ba).symm 1) =
        (detCoordinate pa).symm 1 ⊗ₜ[R]
          (detCoordinate pa).symm 1 := by
    have h := localNormSquareAlongMultiplication_generator ba ma
      (originalPOverLocalB_frame C E a v)
      (originalPOverLocalB_frame C E a v)
    simpa only [originalPOverLocalB_basis,
      originalTOverLocalB_basis,
      detCoordinate_symm_apply] using h
  have hNew :
      localNormSquareAlongMultiplication bb mb
        ((detCoordinate tb).symm 1 ⊗ₜ[R]
          (detCoordinate bb).symm 1) =
        (detCoordinate pb).symm 1 ⊗ₜ[R]
          (detCoordinate pb).symm 1 := by
    have h := localNormSquareAlongMultiplication_generator bb mb
      (originalPOverLocalB_frame C E b v)
      (originalPOverLocalB_frame C E b v)
    simpa only [originalPOverLocalB_basis,
      originalTOverLocalB_basis,
      detCoordinate_symm_apply] using h
  exact normalizedNormSquare_frameTransition
    (detCoordinate ta) (detCoordinate pa) (detCoordinate ba)
    (detCoordinate tb) (detCoordinate pb) (detCoordinate bb)
    (localNormSquareAlongMultiplication ba ma)
    (localNormSquareAlongMultiplication bb mb)
    w u (LinearEquiv.refl R (⋀[R]^n B))
    hSquare' hOld hNew

end ArithCoh.Mumford.OriginalS6Divisor
