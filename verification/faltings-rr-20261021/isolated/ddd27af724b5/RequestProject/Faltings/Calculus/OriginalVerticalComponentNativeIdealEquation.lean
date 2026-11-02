module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualOpenLineFrame
public import Mathlib.RingTheory.Ideal.Basis
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-!
# A native rank-one ideal basis determines its SAME ideal equation

A rank-one frame of an abstract sheaf is not automatically an effective
Cartier divisor. The relevant algebra is that the section basis must
identify with the original kernel submodule in the original coordinate
ring. The two generic lemmas below take an ACTUAL ideal I and a genuine
basis of that very ideal, not an unrelated free module.

On a domain, provided I is not zero, its basis generator is regular
and the equation is exactly I = (t). There is no independent equation
parameter or nonzerodivisor assumption.

This algebraic bridge applies to the actual original vertical-component
affine charts after the sheaf/isomorphism square. Verification status is
recorded in the accompanying focused receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open Module

namespace ArithCoh.Faltings.Calculus

/-- A singleton basis OF THE LITERAL IDEAL yields a principal equation
for THAT ideal, not merely a projective abstract rank-one module. -/
theorem originalNativeIdeal_span_of_unitBasis
    {R : Type*} [CommRing R]
    (I : Ideal R) (b : Basis Unit R I) :
    I = Ideal.span {((b () : I) : R)} := by
  classical
  apply le_antisymm
  · intro a ha
    let w : I := ⟨a,ha⟩
    have hw := b.sum_repr w
    have hcoeff : (b.repr w) () * ((b () : I) : R) = a := by
      have heq := congrArg (fun u : I => (u : R)) hw
      simpa [w, Fintype.sum_unique, smul_eq_mul] using heq
    exact Ideal.mem_span_singleton'.mpr ⟨(b.repr w) (), hcoeff⟩
  · apply Ideal.span_le.mpr
    intro t ht
    have ht' : t = ((b () : I) : R) := Set.mem_singleton_iff.mp ht
    subst t
    exact (b ()).property

/-- For an ACTUAL nonzero ideal in a domain, that same canonical
basis generator is a nonzerodivisor. No regular equation is supplied. -/
theorem originalNativeIdeal_unitBasis_generator_regular
    {R : Type*} [CommRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊥)
    (b : Basis Unit R I) :
    ((b () : I) : R) ∈ nonZeroDivisors R := by
  have ht : ((b () : I) : R) ≠ 0 := by
    intro ht
    apply hI
    rw [originalNativeIdeal_span_of_unitBasis I b]
    simp only [ht, Ideal.span_singleton_zero]
  exact mem_nonZeroDivisors_iff_ne_zero.mpr ht

end ArithCoh.Faltings.Calculus
