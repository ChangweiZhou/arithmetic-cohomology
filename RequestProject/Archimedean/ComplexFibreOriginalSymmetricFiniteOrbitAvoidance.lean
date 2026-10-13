import RequestProject.Archimedean.ComplexFibreOriginalSymmetricInvariantNormOpen
import Mathlib.RingTheory.Ideal.Operations

/-!
# Finite orbit prime avoidance for TRUE involution-fixed elements

Let A be ANY commutative k-algebra with actual algebra automorphism
τ of order two; let J⊆A be an IDEAL stable under τ. For any
prime ideal P with J not contained in P, we construct an
INVARIANT element of J outside P, not merely a non-invariant
element outside P.

Indeed Q=τ^{-1}P is an ideal. Stability and τ²=id imply
J not contained in Q. Pinned Mathlib's Ideal.subset_union
states that an ideal contained in a union of TWO ideals must
be contained in one of them, WITHOUT requiring primality.
Consequently there is a∈J outside both P and Q. Its
ACTUAL orbit product n=a*τ(a) lies in J and is τ-fixed;
the primality of P gives n∉P.

The output is a genuine member of the already constructed
fixed SUBALGEBRA A^τ, which will be used as the local
denominator for invariant-principal neighborhoods of the
ORIGINAL scheme quotient charts. It uses no inverse of 2
and remains valid with nilpotents or zero divisors in A.

No Lean/Lake/CI; uncompiled source U, not certified.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Archimedean

universe u v

/-- Standard TWO-ideal avoidance, directly from pinned
Mathlib Ideal.subset_union. No field cardinality hypothesis. -/
theorem originalIdeal_exists_mem_notMem_two
    {A : Type u} [CommRing A] (J P Q : Ideal A)
    (hP : ¬ J ≤ P) (hQ : ¬ J ≤ Q) :
    ∃ a : A, a ∈ J ∧ a ∉ P ∧ a ∉ Q := by
  have hAvoid : ¬ (J : Set A) ⊆ (P : Set A) ∪ (Q : Set A) := by
    intro h
    rcases Ideal.subset_union.mp h with hJP | hJQ
    · exact hP hJP
    · exact hQ hJQ
  obtain ⟨a, ha, hNot⟩ := Set.not_subset.mp hAvoid
  exact ⟨a, ha, (not_or.mp hNot).1, (not_or.mp hNot).2⟩

/-- An ideal J preserved by a TRUE involution and not
contained in a prime P also avoids the inverse-image
ideal τ^{-1}P. This remains true even if P is not τ-stable. -/
theorem originalInvolutiveStableIdeal_not_le_comap
    {k : Type u} {A : Type v} [CommRing k]
    [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) (hτ : ∀ a, τ (τ a) = a)
    (J P : Ideal A)
    (hstable : ∀ a ∈ J, τ a ∈ J)
    (hJP : ¬ J ≤ P) :
    ¬ J ≤ P.comap τ.toRingHom := by
  intro hJQ
  apply hJP
  intro a ha
  have hτa := hstable a ha
  have hback : τ (τ a) ∈ P := hJQ hτa
  simpa only [hτ a] using hback

/-- Finite-orbit avoidance with a NORMALIZED ACTUAL FIXED RING
element, including zero divisors and nonreduced rings. -/
theorem originalInvolutiveStableIdeal_exists_fixedNorm
    {k : Type u} {A : Type v} [CommRing k]
    [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) (hτ : ∀ a, τ (τ a) = a)
    (J P : Ideal A)
    (hstable : ∀ a ∈ J, τ a ∈ J)
    (hP : P.IsPrime) (hJP : ¬ J ≤ P) :
    ∃ n : originalInvolutiveFixedSubalgebra τ,
      (n : A) ∈ J ∧ (n : A) ∉ P := by
  let Q : Ideal A := P.comap τ.toRingHom
  have hJQ : ¬ J ≤ Q :=
    originalInvolutiveStableIdeal_not_le_comap τ hτ J P hstable hJP
  obtain ⟨a, haJ, haP, haQ⟩ :=
    originalIdeal_exists_mem_notMem_two J P Q hJP hJQ
  have hτaP : τ a ∉ P := by
    intro h
    exact haQ (show a ∈ Q from h)
  have hNormMem : a * τ a ∈ J :=
    J.mul_mem_right (τ a) haJ
  have hNormNotMem : a * τ a ∉ P := by
    intro h
    rcases hP.mul_mem h with hp₁ | hp₂
    · exact haP hp₁
    · exact hτaP hp₂
  refine ⟨originalInvolutiveNorm τ hτ a, ?_, ?_⟩
  · exact hNormMem
  · exact hNormNotMem

end ArithCoh.Archimedean
