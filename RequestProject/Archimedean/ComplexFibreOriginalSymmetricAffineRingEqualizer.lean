import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantQuadratic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Involution-fixed original coordinate rings have the exact affine equalizer property

The new global Faltings symmetric scheme candidate already glues
the *actual* original fixed rings Γ(U×_ℂU, O)^swap and constructs a
surjective global map invariant under the genuine ordered-pair scheme swap.

The first categorical-quotient obstruction is NOT surjectivity but
the universal factorization of invariant morphisms. At the affine
coordinate level this can be proved with no geometry conjecture:

For ANY commutative ring R (not necessarily a ℂ-algebra), an actual
ring hom φ:R→A satisfying τ(φ(r))=φ(r) for every r has a unique
factorization R→A^τ→A. Conversely every map factoring through
A^τ is fixed by τ. This is the strict EQUALIZER property of
the actual fixed subalgebra A^τ (not a chosen ℂ[x,y] fixture).

The source proves the ring-level existence and uniqueness,
and the criterion for factorability using actual ring homomorphisms.
It allows arbitrary affine target schemes Spec R later;
no artificial hypothesis that R is defined over ℂ is needed.
The next iteration must attach the SAME original B_U.isoSpec
and q_U: B_U→Spec Γ(B_U)^τ to this universal property,
and then glue the local factorizations across genuine overlap maps.

This module makes no claim that the current global glued scheme is
a categorical quotient. No Lean/Lake/CI or kernel check performed;
new source U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

universe u v w

/-- A ring homomorphism whose image is fixed by an ACTUAL k-algebra
automorphism factors through its true invariant subalgebra as a
homomorphism of RINGS. No k-algebra structure on the source R is
assumed, so this can serve arbitrary affine scheme targets. -/
def originalInvolutiveFixedSubalgebra_ringLift
    {k : Type u} {A : Type v} {R : Type w}
    [CommRing k] [CommRing A] [CommRing R] [Algebra k A]
    (τ : A ≃ₐ[k] A) (φ : R →+* A)
    (hφ : ∀ r : R, τ (φ r) = φ r) :
    R →+* originalInvolutiveFixedSubalgebra τ where
  toFun r := ⟨φ r, hφ r⟩
  map_zero' := Subtype.ext (map_zero φ)
  map_one' := Subtype.ext (map_one φ)
  map_add' r s := Subtype.ext (map_add φ r s)
  map_mul' r s := Subtype.ext (map_mul φ r s)

/-- The factorization uses exactly the true inclusion
A^τ ↪ A, with no alteration of the original carrier ring. -/
theorem originalInvolutiveFixedSubalgebra_ringLift_comp
    {k : Type u} {A : Type v} {R : Type w}
    [CommRing k] [CommRing A] [CommRing R] [Algebra k A]
    (τ : A ≃ₐ[k] A) (φ : R →+* A)
    (hφ : ∀ r : R, τ (φ r) = φ r) :
    (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom.comp
      (originalInvolutiveFixedSubalgebra_ringLift τ φ hφ) = φ := by
  ext r
  rfl

/-- Strict UNIQUENESS of the ring lift through the same
actual fixed subalgebra, proved on the subtype carriers. -/
theorem originalInvolutiveFixedSubalgebra_ringLift_unique
    {k : Type u} {A : Type v} {R : Type w}
    [CommRing k] [CommRing A] [CommRing R] [Algebra k A]
    (τ : A ≃ₐ[k] A) (φ : R →+* A)
    (hφ : ∀ r : R, τ (φ r) = φ r)
    (ψ : R →+* originalInvolutiveFixedSubalgebra τ)
    (hψ : (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom.comp ψ = φ) :
    ψ = originalInvolutiveFixedSubalgebra_ringLift τ φ hφ := by
  ext r
  apply Subtype.ext
  exact RingHom.congr_fun hψ r

/-- Exact iff characterizing the image of the genuine fixed-ring
inclusion on homomorphisms from ANY commutative ring R.
This is the affine algebra equalizer producer needed by
the original local quotient universal property. -/
theorem originalInvolutiveFixedSubalgebra_factor_iff
    {k : Type u} {A : Type v} {R : Type w}
    [CommRing k] [CommRing A] [CommRing R] [Algebra k A]
    (τ : A ≃ₐ[k] A) (φ : R →+* A) :
    (∃ ψ : R →+* originalInvolutiveFixedSubalgebra τ,
      (Subalgebra.val (originalInvolutiveFixedSubalgebra τ)).toRingHom.comp ψ = φ) ↔
      ∀ r : R, τ (φ r) = φ r := by
  constructor
  · rintro ⟨ψ, rfl⟩ r
    exact (ψ r).property
  · intro hφ
    exact ⟨originalInvolutiveFixedSubalgebra_ringLift τ φ hφ,
      originalInvolutiveFixedSubalgebra_ringLift_comp τ φ hφ⟩

end ArithCoh.Archimedean
