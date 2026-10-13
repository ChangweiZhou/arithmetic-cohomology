module

public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransition
public import RequestProject.Mumford.OriginalS6ExteriorFrameScalarBridge
public import RequestProject.Mumford.OriginalS6FixedFinDeterminantTransition

/-!
# H12: exact SEMILINEAR bridge from the geometric determinant scalar to K

The earlier two H12 modules establish independently:

(1) `semilinearTwoBasisTransition`:
    If the ACTUAL F_v-linear coefficient atlas change and two
    K-linear generic section comparisons commute, the determinant
    of the transported local K-bases is the sigma_v image of the
    determinant of the original F_v-bases.

(2) `frameTransitionScalar_exteriorMap_eq_det` and
    `basisTransition_scalarExtension`:
    The real geometric top exterior scalar of a finite free
    R_v-coefficient map, after F_v scalar extension, is exactly
    its ordinary basis determinant under R_v→F_v.

(3) `originalLocalReferenceChangeScalar_fixedFin`:
    The ACTUAL original S6 delta-reference scalar uses one
    COMMON order-preserving finite index cast; no independently
    chosen permutation sign survives.

This file composes the FIRST TWO proofs. For a genuine
original height-one setup S=R_v, F=Frac(S), K the original
number field, sigma:F~=K normalized on S, actual S-local
modules N,N', real change u:N~=_S N', and their TRUE
F-to-K generic maps eN,eN' to one unchanged vector space Z,
the result is

  detScalar(b^K,c^K,id_Z)
    = algebraMap S K
      (frameTransitionScalar(detCoordinate b,
                             detCoordinate c,
                             exteriorMapEquiv u)).

The ONLY nonformal hypothesis is the original sheaf-H0
generic-square coherence
    eN = (u base-changed and viewed K-linearly);eN'.

This hypothesis is NOT a norm, determinant scalar or Picard
class equality: it is about the original coefficient-section
maps. `OriginalS6HeightOneH0AlgebraNaturality` has now
authored exactly that kind of fixed-H0 naturality for the
intrinsic sheaf models. The final original S6 specialization
must compare those with the native H0 chart adapters.

No Lean/Lake/CI. All source candidates uncompiled.
-/

@[expose] public section
noncomputable section

open ArithCoh.SerreLambda
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

section GenuineScalarTransportedBases

variable {S F K N N' Z : Type*}
  [CommRing S] [Field F] [Field K]
  [Algebra S F] [Algebra S K]
  [AddCommGroup N] [Module S N]
  [AddCommGroup N'] [Module S N']
  [AddCommGroup Z] [Module K Z]
  [Module K (F ⊗[S] N)] [Module K (F ⊗[S] N')]
  {n : ℕ}

/-- **Complete H12 geometric→fixed-generic scalar comparison.**
The two transported K-bases are made solely from the actual
local integral S-bases, native base change S→F, the real
field equivalence sigma, and the genuine K-linear maps to
the SAME original generic H0 space Z.

Its one compatibility hypothesis is the commutativity
of that ORIGINAL H0 sheaf-section square. -/
theorem semilinearExteriorFrameTransition_toFixedK
    (sigma : F ≃+* K)
    (hσ : ∀ s : S, sigma (algebraMap S F s) = algebraMap S K s)
    (hN : ∀ (x : F) (z : F ⊗[S] N), sigma x • z = x • z)
    (hN' : ∀ (x : F) (z : F ⊗[S] N'), sigma x • z = x • z)
    (b : Module.Basis (Fin n) S N)
    (c : Module.Basis (Fin n) S N')
    (u : N ≃ₗ[S] N')
    (uK : (F ⊗[S] N) ≃ₗ[K] (F ⊗[S] N'))
    (hu : ∀ z : F ⊗[S] N,
        uK z = (LinearEquiv.baseChange S F _ _ u) z)
    (eN : (F ⊗[S] N) ≃ₗ[K] Z)
    (eN' : (F ⊗[S] N') ≃ₗ[K] Z)
    (he : eN = uK.trans eN') :
    determinantScalar
      (((b.baseChange F).mapCoeffs sigma hN).map eN)
      (((c.baseChange F).mapCoeffs sigma hN').map eN')
      (LinearEquiv.refl K Z) =
    algebraMap S K
      (frameTransitionScalar (detCoordinate b)
        (detCoordinate c) (exteriorMapEquiv n u)) := by
  calc
    determinantScalar
        (((b.baseChange F).mapCoeffs sigma hN).map eN)
        (((c.baseChange F).mapCoeffs sigma hN').map eN')
        (LinearEquiv.refl K Z) =
      sigma (determinantScalar
        (b.baseChange F) (c.baseChange F)
        (LinearEquiv.baseChange S F _ _ u)) :=
      semilinearTwoBasisTransition sigma hN hN'
        (b.baseChange F) (c.baseChange F)
        (LinearEquiv.baseChange S F _ _ u)
        uK hu eN eN' he
    _ = sigma (algebraMap S F (determinantScalar b c u)) := by
      rw [← basisTransition_scalarExtension b c u]
      rfl
    _ = algebraMap S K (determinantScalar b c u) :=
      hσ (determinantScalar b c u)
    _ = algebraMap S K
        (frameTransitionScalar (detCoordinate b)
          (detCoordinate c) (exteriorMapEquiv n u)) := by
      rw [frameTransitionScalar_exteriorMap_eq_det]

end GenuineScalarTransportedBases

end ArithCoh.Mumford.OriginalS6Divisor
