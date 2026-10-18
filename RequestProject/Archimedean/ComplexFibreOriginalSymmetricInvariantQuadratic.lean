import RequestProject.Mumford.SymmetricSquareAffineCover
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# A genuine involution's affine invariant ring: the quadratic integral producer

The original universal ordered parameter B carries a *scheme* involution,
constructed in ComplexFibreOriginalOrderedUniversalDoubleSwap. To form
a quotient locally, first consider ANY invariant affine neighborhood on
which that morphism induces an involutive algebra automorphism.

This module proves the needed general local algebra for the ACTUAL
coordinate ring of such an invariant neighborhood, rather than
applying the affine-line polynomial fixture to an arbitrary genus curve.

For an involutive k-algebra automorphism τ of a commutative k-algebra A,
let S be the *actual fixed subalgebra* of τ. The elements

  Tr_τ(x) = x + τ(x) ∈ S
  Nm_τ(x) = x τ(x) ∈ S

are constructed as genuine elements of S. Every x ∈ A satisfies
  x² - Tr_τ(x) x + Nm_τ(x) = 0.
The monic degree-two equation proves that A is integral over S.

Consequently Spec A → Spec S is an ACTUAL affine scheme morphism,
and the coordinate-ring extension is integral. Nothing here asserts
the finite-type or finite-flat rank-two property for general A/S:
that special conclusion holds only after the original quotient
charts, their fixed subalgebra presentations, and their gluing
are produced. In particular this file does not identify Spec S
with a global Sym² of the original complex curve.

NO Lean/Lake/CI run. Source proof candidate U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open Polynomial

namespace ArithCoh.Archimedean

universe u v

variable {k : Type u} {A : Type v}
  [CommRing k] [CommRing A] [Algebra k A]

/-- The ACTUAL fixed-coordinate subalgebra of an involution, with
no generators imposed and no substitution by polynomial variables. -/
def originalInvolutiveFixedSubalgebra (τ : A ≃ₐ[k] A) : Subalgebra k A where
  carrier := {x : A | τ x = x}
  zero_mem' := by
    change τ (0 : A) = 0
    exact map_zero τ
  one_mem' := by
    change τ (1 : A) = 1
    exact map_one τ
  add_mem' := by
    intro x y hx hy
    change τ (x + y) = x + y
    rw [map_add, hx, hy]
  mul_mem' := by
    intro x y hx hy
    change τ (x * y) = x * y
    rw [map_mul, hx, hy]
  algebraMap_mem' := by
    intro a
    change τ (algebraMap k A a) = algebraMap k A a
    exact τ.commutes a

/-- The actual trace-like coefficient, fixed by the involution. -/
def originalInvolutiveTrace (τ : A ≃ₐ[k] A)
    (hτ : ∀ x : A, τ (τ x) = x) (x : A) :
    originalInvolutiveFixedSubalgebra τ :=
  ⟨x + τ x, by
    change τ (x + τ x) = x + τ x
    rw [map_add, hτ x]
    exact add_comm (τ x) x⟩

/-- The actual norm-like coefficient, including nilpotent rings. -/
def originalInvolutiveNorm (τ : A ≃ₐ[k] A)
    (hτ : ∀ x : A, τ (τ x) = x) (x : A) :
    originalInvolutiveFixedSubalgebra τ :=
  ⟨x * τ x, by
    change τ (x * τ x) = x * τ x
    rw [map_mul, hτ x]
    exact mul_comm (τ x) x⟩

/-- Monic quadratic relation on the true original affine-ring carrier.
No restriction to fields, domains, or distinct points is needed. -/
theorem originalInvolutive_quadratic_relation
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x)
    (x : A) :
    x ^ 2 -
      (originalInvolutiveTrace τ hτ x : A) * x +
      (originalInvolutiveNorm τ hτ x : A) = 0 := by
  change x ^ 2 - (x + τ x) * x + (x * τ x) = 0
  ring

/-- The actual coordinate algebra is integral over the ring of fixed
elements, with an EXPLICIT monic quadratic polynomial for each point.
This gives the indispensable local integrality input for Sym². -/
theorem originalInvolutiveFixedSubalgebra_isIntegral
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x) :
    Algebra.IsIntegral (originalInvolutiveFixedSubalgebra τ) A := by
  let S := originalInvolutiveFixedSubalgebra τ
  letI : Algebra S A := inferInstance
  refine ⟨fun x => ?_⟩
  let t : S := originalInvolutiveTrace τ hτ x
  let n : S := originalInvolutiveNorm τ hτ x
  let p : S[X] := X ^ 2 + (C (-t) * X + C n)
  have hp : p.Monic := by
    dsimp [p]
    apply monic_X_pow_add
    exact degree_linear_le.trans_lt
      (WithBot.coe_lt_coe.mpr (by norm_num : (1 : ℕ) < 2))
  refine ⟨p, hp, ?_⟩
  change p.aeval x = 0
  have he : p.aeval x = x ^ 2 - (t : A) * x + (n : A) := by
    have hc : ∀ s : S, algebraMap S A s = (s : A) := fun _ => rfl
    simp only [p, map_add, map_mul, map_pow, aeval_X, aeval_C,
      map_neg, hc]
    ring
  rw [he]
  exact originalInvolutive_quadratic_relation τ hτ x

/-- Genuine AFFINE scheme built from the actual involution-fixed ring;
it is a quotient CANDIDATE on each true invariant affine neighborhood,
not the global symmetric square. -/
abbrev originalInvolutiveAffineQuotient (τ : A ≃ₐ[k] A) : Scheme :=
  Spec (CommRingCat.of (originalInvolutiveFixedSubalgebra τ))

/-- The true Spec morphism of the inclusion of invariant functions. -/
def originalInvolutiveAffineQuotientMap (τ : A ≃ₐ[k] A) :
    Spec (CommRingCat.of A) ⟶
      originalInvolutiveAffineQuotient τ :=
  Spec.map (CommRingCat.ofHom
    (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom)

/-- Its coordinate-ring map is integral, with no assumption that A/S
is already finite free. The corresponding scheme morphism is integral. -/
theorem originalInvolutiveAffineQuotientMap_isIntegral
    (τ : A ≃ₐ[k] A) (hτ : ∀ x : A, τ (τ x) = x) :
    IsIntegralHom (originalInvolutiveAffineQuotientMap τ) := by
  letI : Algebra (originalInvolutiveFixedSubalgebra τ) A := inferInstance
  have h := originalInvolutiveFixedSubalgebra_isIntegral τ hτ
  unfold originalInvolutiveAffineQuotientMap
  rw [IsIntegralHom.SpecMap_iff]
  exact algebraMap_isIntegral_iff.mpr h

end ArithCoh.Archimedean
