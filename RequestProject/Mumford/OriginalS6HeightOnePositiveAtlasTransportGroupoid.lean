module

public import RequestProject.Mumford.OriginalS6HeightOneIntrinsicSectionGroupoid
public import RequestProject.Mumford.OriginalS6HeightOneAtlasRefinementFactorization
public import RequestProject.Mumford.FiniteNormGeometricNaturality
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# G1.9 — ACTUAL original height-one positive determinant atlas transport groupoid

The existing original Cartier atlas changes are genuine B_v-linear
equivalences of P'_v = Gamma(E,omega|E) and T'_v = Gamma(E,omega²|E)
in their chart presentations. Their composition is already proved
by the original intrinsic-sheaf section groupoid.

The norm source is the POSITIVE integral determinant ratio
   det(T'_v) tensor (det(P'_v))^dual.
Its induced atlas transport MUST use the inverse dual on the second
factor. Likewise the norm target is
   det(P'_v) tensor (det(B_v))^dual,
with the B_v-factor left UNCHANGED.

This module constructs those exact transports as actual R_v-linear
equivalences, and PROVES (rather than assumes) their three-atlas
composition and identity laws. The proof reuses the previously proved
`exteriorMapEquiv_trans` and native
`LinearEquiv.dualMap_trans`; the contravariant direction is not
replaced by a scalar/Picard-class identity.

These laws hold for the genuine outer arrows a->mixed and
reverseMixed->b, as well as arbitrary triple choices of
original omega atlases, independently of whether a separate
multiplication-naturality square is already known.

Remaining G1.9 is the geometric equality of chart-induced
intrinsic multiplications identified in
`OriginalS6AtlasIntrinsicMultiplicationBisection`.
It is still required to prove the norm maps themselves are
natural along these arrows; the transport groupoid alone is not
norm gluing.

Uncompiled source candidate. No Lean/Lake/Actions/axiom audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section PositiveDeterminantFunctor

variable {R P P' P'' T T' T'' B : Type*}
  [CommRing R]
  [AddCommGroup P] [Module R P]
  [AddCommGroup P'] [Module R P']
  [AddCommGroup P''] [Module R P'']
  [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module R T']
  [AddCommGroup T''] [Module R T'']
  [AddCommGroup B] [Module R B]
  (n : ℕ)

/-- POSITIVE source determinant transport on a genuine change
P->P', T->T', with the required inverse-dual P map. -/
noncomputable def positiveAtlasSourceDetTransport
    (u : P ≃ₗ[R] P') (w : T ≃ₗ[R] T') :
    ((⋀[R]^n T) ⊗[R] Module.Dual R (⋀[R]^n P)) ≃ₗ[R]
      ((⋀[R]^n T') ⊗[R] Module.Dual R (⋀[R]^n P')) :=
  TensorProduct.congr (exteriorMapEquiv n w)
    (exteriorMapEquiv n u).symm.dualMap

/-- POSITIVE target determinant transport; the original finite
Cartier algebra B stays the SAME, including its inverse dual. -/
noncomputable def positiveAtlasTargetDetTransport
    (u : P ≃ₗ[R] P') :
    ((⋀[R]^n P) ⊗[R] Module.Dual R (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n P') ⊗[R] Module.Dual R (⋀[R]^n B)) :=
  TensorProduct.congr (exteriorMapEquiv n u)
    (LinearEquiv.refl R (Module.Dual R (⋀[R]^n B)))

/-- Positive source transport composes EXACTLY, including its
contravariant determinant-dual factor. No auxiliary generators. -/
theorem positiveAtlasSourceDetTransport_trans
    (u : P ≃ₗ[R] P') (u' : P' ≃ₗ[R] P'')
    (w : T ≃ₗ[R] T') (w' : T' ≃ₗ[R] T'') :
    (positiveAtlasSourceDetTransport n u w).trans
       (positiveAtlasSourceDetTransport n u' w') =
      positiveAtlasSourceDetTransport n (u.trans u') (w.trans w') := by
  unfold positiveAtlasSourceDetTransport
  rw [← TensorProduct.congr_trans]
  congr 1
  · exact exteriorMapEquiv_trans n w w'
  · have hu : (exteriorMapEquiv n u').symm.trans
        (exteriorMapEquiv n u).symm =
        (exteriorMapEquiv n (u.trans u')).symm := by
      rw [exteriorMapEquiv_trans]
      rfl
    calc
      ((exteriorMapEquiv n u).symm.dualMap).trans
          (exteriorMapEquiv n u').symm.dualMap =
        ((exteriorMapEquiv n u').symm.trans
          (exteriorMapEquiv n u).symm).dualMap :=
          LinearEquiv.dualMap_trans
            (exteriorMapEquiv n u').symm
            (exteriorMapEquiv n u).symm
      _ = _ := by rw [hu]

/-- Positive target transport composes; the B-dual map stays
LITERALLY the identity through every original atlas change. -/
theorem positiveAtlasTargetDetTransport_trans
    (u : P ≃ₗ[R] P') (u' : P' ≃ₗ[R] P'') :
    (positiveAtlasTargetDetTransport (B := B) n u).trans
      (positiveAtlasTargetDetTransport (B := B) n u') =
      positiveAtlasTargetDetTransport (B := B) n (u.trans u') := by
  unfold positiveAtlasTargetDetTransport
  rw [← TensorProduct.congr_trans, exteriorMapEquiv_trans]
  simp

/-- Identity on the POSITIVE determinant source is exact and
preserves every genuine local integral generator. -/
theorem positiveAtlasSourceDetTransport_refl :
    positiveAtlasSourceDetTransport
      (P := P) (T := T) n
      (LinearEquiv.refl R P) (LinearEquiv.refl R T) =
        LinearEquiv.refl R
          ((⋀[R]^n T) ⊗[R] Module.Dual R (⋀[R]^n P)) := by
  unfold positiveAtlasSourceDetTransport
  simp [exteriorMapEquiv]

/-- Same identity law for the positive target. -/
theorem positiveAtlasTargetDetTransport_refl :
    positiveAtlasTargetDetTransport (B := B) n
      (LinearEquiv.refl R P) =
      LinearEquiv.refl R
        ((⋀[R]^n P) ⊗[R] Module.Dual R (⋀[R]^n B)) := by
  unfold positiveAtlasTargetDetTransport
  simp [exteriorMapEquiv]

end PositiveDeterminantFunctor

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

/-- The genuine positive local norm source transport induced by
the ORIGINAL B_v-linear omega and squared-omega chart changes. -/
noncomputable def originalHeightOnePositiveSourceAtlasTransport :=
  positiveAtlasSourceDetTransport
    (Module.finrank (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v))
    ((originalOmegaHeightOneAtlasChange C E a b v).restrictScalars
      (originalBaseAtPrime C E a v))
    ((originalOmegaSquaredHeightOneAtlasChange C E a b v).restrictScalars
      (originalBaseAtPrime C E a v))

/-- The corresponding positive norm TARGET transport on P/B,
where the original localized finite-divisor B remains unchanged. -/
noncomputable def originalHeightOnePositiveTargetAtlasTransport :=
  positiveAtlasTargetDetTransport
    (B := originalBAtPrime C E a v)
    (Module.finrank (originalBaseAtPrime C E a v)
      (originalBAtPrime C E a v))
    ((originalOmegaHeightOneAtlasChange C E a b v).restrictScalars
      (originalBaseAtPrime C E a v))

/-- The actual original two-atlas POSITIVE determinant source
transport satisfies a true three-atlas cocycle, including
the inverse-dual and top exterior-power factors. -/
theorem originalHeightOnePositiveSourceAtlasTransport_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalHeightOnePositiveSourceAtlasTransport C E a b v).trans
      (originalHeightOnePositiveSourceAtlasTransport C E b c v) =
      originalHeightOnePositiveSourceAtlasTransport C E a c v := by
  unfold originalHeightOnePositiveSourceAtlasTransport
  rw [positiveAtlasSourceDetTransport_trans]
  rw [← LinearEquiv.restrictScalars_trans,
    originalOmegaHeightOneAtlasChange_trans C E a b v c,
    ← LinearEquiv.restrictScalars_trans,
    originalOmegaSquaredHeightOneAtlasChange_trans C E a b v c]

/-- The actual original positive P/B target transport also
satisfies the genuine triple-atlas cocycle. -/
theorem originalHeightOnePositiveTargetAtlasTransport_trans
    (c : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf) :
    (originalHeightOnePositiveTargetAtlasTransport C E a b v).trans
      (originalHeightOnePositiveTargetAtlasTransport C E b c v) =
      originalHeightOnePositiveTargetAtlasTransport C E a c v := by
  unfold originalHeightOnePositiveTargetAtlasTransport
  rw [positiveAtlasTargetDetTransport_trans]
  rw [← LinearEquiv.restrictScalars_trans,
    originalOmegaHeightOneAtlasChange_trans C E a b v c]

end ArithCoh.Mumford.OriginalS6Divisor
