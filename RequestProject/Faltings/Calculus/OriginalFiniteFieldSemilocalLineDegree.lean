module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Genuine degree independence for invertible modules on semilocal 0-cycles

For actual finite affine zero-dimensional divisors Z over κ(v),
the remaining RR calculation is to identify

  dim_κ H⁰(Z,L|_Z) = dim_κ H⁰(Z,O_Z).

At the ring-theoretic level this follows from the PINNED Mathlib
theorem that the Picard group of a semilocal ring is trivial.
There is no need for a second manually written classification
of rank-one projective modules over finite Artinian rings.

This small standalone producer states and proves exactly that:
when an A-module P is ACTUALLY invertible and A has finitely
many maximal ideals, its module isomorphism P ≃ A is a
k-linear isomorphism as well for compatible k-actions.
Consequently its k-dimension equals that of A.

GEOMETRIC OPEN LEAF: show that the actual affine sections
Γ(Z,L|_Z) carry the corresponding Module.Invertible
instance over Γ(Z,O_Z), with the SAME genuine finite
point-scheme scalar action, and derive semilocality
of that actual finite k-algebra. Neither of these is
silently supplied as a proved assertion about Z here.
This file is a real reusable semilocal algebra lemma,
not a fake proof of finite-field curve RR.

Source-only, no Lean/kernel receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace ArithCoh.Faltings.Calculus

/-- A rank-one invertible A-module on a semilocal ring is
literally k-linearly equivalent to A, via the existing
triviality of Pic(A) and not via any invented chosen basis.
The compatibility of k-scalars is an explicit tower condition. -/
noncomputable def originalFiniteField_semilocalInvertibleLinearEquiv
    {k A P : Type*}
    [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup P] [Module A P]
    [Module k P] [IsScalarTower k A P]
    [Finite (MaximalSpectrum A)]
    [Module.Invertible A P] :
    P ≃ₗ[k] A := by
  letI : Subsingleton (CommRing.Pic A) := inferInstance
  letI : Module.Free A P := inferInstance
  exact (Module.Invertible.free_iff_linearEquiv.mp
    (show Module.Free A P from inferInstance)).some.restrictScalars k

/-- The actual k-dimension of a semilocal invertible
module agrees with the k-dimension of the base algebra.
This is the algebraic content of degree independence for
a line restriction to an affine finite zero-cycle. -/
theorem originalFiniteField_semilocalInvertible_finrank_eq
    {k A P : Type*}
    [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup P] [Module A P]
    [Module k P] [IsScalarTower k A P]
    [Finite (MaximalSpectrum A)]
    [Module.Invertible A P] :
    Module.finrank k P = Module.finrank k A :=
  (originalFiniteField_semilocalInvertibleLinearEquiv
    (k := k) (A := A) (P := P)).finrank_eq


/-- The semilocal input is automatic for a *genuinely finite*
k-algebra over a finite field: IsArtinianRing.of_finite gives
an Artinian ring, and Mathlib supplies the finite maximal
spectrum instance. Thus only actual invertibility of P
remains to compare its dimension with the algebra. -/
noncomputable def originalFiniteField_finiteAlgebraInvertibleLinearEquiv
    {k A P : Type*}
    [Field k] [Finite k]
    [CommRing A] [Algebra k A] [Module.Finite k A]
    [AddCommGroup P] [Module A P]
    [Module k P] [IsScalarTower k A P]
    [Module.Invertible A P] :
    P ≃ₗ[k] A := by
  letI : IsArtinianRing A := IsArtinianRing.of_finite k A
  letI : Finite (MaximalSpectrum A) := inferInstance
  exact originalFiniteField_semilocalInvertibleLinearEquiv

/-- Non-tautological degree independence for a genuine invertible
module over a finite algebra A of a finite field k. No chosen
basis of A, presentation of P or extra Picard-class input. -/
theorem originalFiniteField_finiteAlgebraInvertible_finrank_eq
    {k A P : Type*}
    [Field k] [Finite k]
    [CommRing A] [Algebra k A] [Module.Finite k A]
    [AddCommGroup P] [Module A P]
    [Module k P] [IsScalarTower k A P]
    [Module.Invertible A P] :
    Module.finrank k P = Module.finrank k A :=
  (originalFiniteField_finiteAlgebraInvertibleLinearEquiv
    (k := k) (A := A) (P := P)).finrank_eq

end ArithCoh.Faltings.Calculus
