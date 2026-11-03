module

public import RequestProject.Mumford.FiniteNormSquare
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The finite norm square over a local base

Finite algebras over a local ring are semilocal: every maximal ideal lies
over the unique maximal ideal of the base, and that fiber is finite.
Consequently every invertible module over such an algebra is free. This
derives, rather than assumes, the frames used by the actual finite norm
square. If the algebra is finite flat, its base-ring basis is also derived.

This is the integral local input for descent of the original divisor norm
comparison. It does not yet descend that map over a Dedekind base or prove
the global Mumford isomorphism. Source candidate pending kernel validation.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

variable {R B : Type*} [CommRing R] [IsLocalRing R]
  [CommRing B] [Algebra R B] [Module.Finite R B]

include R in
/-- Every maximal ideal of a finite algebra lies in the finite fiber over
the closed point of the local base. No reducedness or domain is needed. -/
theorem finiteMaximalSpectrum_of_finite_local : Finite (MaximalSpectrum B) := by
  letI : Finite ((IsLocalRing.maximalIdeal R).primesOver B) :=
    (Algebra.QuasiFinite.finite_primesOver (IsLocalRing.maximalIdeal R)).to_subtype
  let f : MaximalSpectrum B → (IsLocalRing.maximalIdeal R).primesOver B := fun m =>
    ⟨m.asIdeal, m.isMaximal.isPrime, ⟨(IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := R) m.asIdeal)).symm⟩⟩
  exact Finite.of_injective f fun a b h =>
    MaximalSpectrum.ext (congrArg Subtype.val h)

include R in
/-- A line over a finite algebra over a local base admits a frame, because
the algebra is semilocal. Its freeness is a conclusion of the geometry. -/
theorem invertible_free_of_finite_local (P : Type*) [AddCommGroup P] [Module B P]
    [Module.Invertible B P] : Module.Free B P := by
  letI := finiteMaximalSpectrum_of_finite_local (R := R) (B := B)
  infer_instance

variable {P Q P' Q' : Type*}
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup P'] [Module B P'] [Module R P'] [IsScalarTower R B P']
  [AddCommGroup Q'] [Module B Q'] [Module R Q'] [IsScalarTower R B Q']
  {n : ℕ}

/-- The actual integral finite norm square with no rank-one frame input.
The finite basis of the algebra cancels from the resulting map. -/
def localFiniteNormSquare (b : Module.Basis (Fin n) R B)
    [Module.Invertible B P] [Module.Invertible B Q] :
    ((⋀[R]^n (P ⊗[B] Q)) ⊗[R] (⋀[R]^n B)) ≃ₗ[R]
      ((⋀[R]^n P) ⊗[R] (⋀[R]^n Q)) := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  letI : Module.Free B Q := invertible_free_of_finite_local (R := R) (B := B) Q
  exact finiteNormSquareFree (P := P) (Q := Q) b

/-- Equality with the normalized wedge map for every choice of frames.
This states canonicity as equality of actual integral linear maps. -/
theorem localFiniteNormSquare_eq (b : Module.Basis (Fin n) R B)
    [Module.Invertible B P] [Module.Invertible B Q]
    (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    localFiniteNormSquare (P := P) (Q := Q) b = finiteNormSquare b e f := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  letI : Module.Free B Q := invertible_free_of_finite_local (R := R) (B := B) Q
  unfold localFiniteNormSquare
  exact finiteNormSquareFree_eq b e f

theorem localFiniteNormSquare_basis_independent (b b' : Module.Basis (Fin n) R B)
    [Module.Invertible B P] [Module.Invertible B Q] :
    localFiniteNormSquare (P := P) (Q := Q) b' = localFiniteNormSquare b := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  letI : Module.Free B Q := invertible_free_of_finite_local (R := R) (B := B) Q
  unfold localFiniteNormSquare
  exact finiteNormSquareFree_basis_independent (P := P) (Q := Q) b b'

/-- The local construction commutes with the actual exterior-power maps
of isomorphisms of the original coefficient modules. -/
theorem localFiniteNormSquare_natural (b : Module.Basis (Fin n) R B)
    [Module.Invertible B P] [Module.Invertible B Q]
    [Module.Invertible B P'] [Module.Invertible B Q']
    (u : P ≃ₗ[B] P') (v : Q ≃ₗ[B] Q') :
    (localFiniteNormSquare (P := P) (Q := Q) b).trans (targetTransport u v) =
      (sourceTransport u v).trans
        (localFiniteNormSquare (P := P') (Q := Q') b) := by
  letI : Module.Free B P := invertible_free_of_finite_local (R := R) (B := B) P
  letI : Module.Free B Q := invertible_free_of_finite_local (R := R) (B := B) Q
  letI : Module.Free B P' := invertible_free_of_finite_local (R := R) (B := B) P'
  letI : Module.Free B Q' := invertible_free_of_finite_local (R := R) (B := B) Q'
  unfold localFiniteNormSquare
  exact finiteNormSquareFree_natural b u v

/-- For a finite flat algebra over a nontrivial local base, both the
algebra basis and coefficient-line frames are produced internally. -/
def localFiniteFlatNormSquare [Nontrivial R] [Module.Flat R B]
    [Module.Invertible B P] [Module.Invertible B Q] :
    ((⋀[R]^(Module.finrank R B) (P ⊗[B] Q)) ⊗[R]
      (⋀[R]^(Module.finrank R B) B)) ≃ₗ[R]
      ((⋀[R]^(Module.finrank R B) P) ⊗[R]
        (⋀[R]^(Module.finrank R B) Q)) := by
  letI : Module.Free R B := Module.free_of_flat_of_isLocalRing
  exact localFiniteNormSquare (Module.finBasis R B)

end ArithCoh.Mumford.FiniteNormSquare
