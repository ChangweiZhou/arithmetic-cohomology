module

public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransitionCore
public import RequestProject.Mumford.OriginalS6ExteriorFrameScalarCore

/-! The actual geometric exterior-frame scalar equals the fixed generic-basis
transition under a genuine coefficient-field equivalence and commuting module
maps. Integral-base determinants use the ring-level basis determinant. -/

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
    _ = sigma (algebraMap S F (c.det (fun i => u (b i)))) := by
      change sigma ((c.baseChange F).det
        (fun i => (LinearEquiv.baseChange S F _ _ u)
          ((b.baseChange F) i))) = _
      rw [basisTransition_scalarExtension]
    _ = algebraMap S K (c.det (fun i => u (b i))) :=
      hσ (c.det (fun i => u (b i)))
    _ = algebraMap S K
        (frameTransitionScalar (detCoordinate b)
          (detCoordinate c) (exteriorMapEquiv n u)) := by
      rw [frameTransitionScalar_exteriorMap_eq_det]

end GenuineScalarTransportedBases

end ArithCoh.Mumford.OriginalS6Divisor
