import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Faltings §2: actual composition length is invariant under quotient algebra and ring equivalence

The target length in Faltings §2 is
  length_(O_X,x) (O_X,x / (I_H + I_v)).
The fibre-stalk comparison constructs a RING EQUIVALENCE from this
quotient to O_(W_v,z), whereas the finite-fibre algebra bridge
naturally gives the SELF-MODULE length of O_(W_v,z).

A ring equivalence alone does not change the coefficient ring
of an arbitrary module length. This file proves the two precise
change-of-scalars steps using pinned Mathlib:

(1) For a SURJECTIVE algebra map R -> S acting on M,
    length_R M = length_S M.
    The proof uses the pinned order isomorphism on submodule
    lattices induced by a bijective semilinear map.

(2) A ring equivalence A ≃+* B identifies the submodule lattices
    of A over A and B over B, hence their SELF-MODULE lengths.

Combining these, for an actual ideal J of a commutative ring A,
  length_A(A/J) = length_(A/J)(A/J),
and then any ring equivalence A/J ≃+* T transports the latter
length exactly to length_T(T).

This does not use local regularity, reducedness, residue-field
degree, or a numerical arithmetic pairing. It is the honest
algebraic change-of-rings predecessor for the original surface.

NOTE: pinned Lean/Mathlib compilation and kernel checks remain
pending. Do not include this WIP source in the accepted umbrella.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- PINNED-VERSION replacement for the newer
`Module.length_eq_of_surjective`. It follows from the
original `Submodule.orderIsoMapComapOfBijective`, rather than
assuming any equality of lengths. -/
theorem originalLength_eq_of_surjective_algebraMap
    {R S M : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M]
    (h : Function.Surjective (algebraMap R S)) :
    Module.length R M = Module.length S M := by
  letI : RingHomSurjective (algebraMap R S) := ⟨h⟩
  let f : M →ₛₗ[algebraMap R S] M :=
    ⟨AddHom.id M, by simp⟩
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective f Function.bijective_id)]

/-- The true quotient A/J has identical composition length as
an A-module and as an A/J-module. It uses the original SURJECTIVE
ideal quotient map; J need not be maximal, radical or finite. -/
theorem originalLength_quotient_eq_self
    {A : Type*} [CommRing A] (J : Ideal A) :
    Module.length A (A ⧸ J) =
      Module.length (A ⧸ J) (A ⧸ J) := by
  have h : Function.Surjective (algebraMap A (A ⧸ J)) :=
    Ideal.Quotient.mk_surjective
  exact originalLength_eq_of_surjective_algebraMap h

/-- A genuine ring equivalence preserves the composition
length of the ring as its OWN regular module. The proof uses
the pinned semilinear equivalence of the two original regular
modules, never an artificial bijection of composition series. -/
theorem originalRingEquiv_selfLength_eq
    {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  have := RingHomInvPair.of_ringEquiv e
  have := this.symm
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComap e.toSemilinearEquiv)]

/-- Exact length transfer through a first-isomorphism
or a genuine geometric stalk quotient equivalence. The
left coefficient ring is the ORIGINAL ambient ring A. -/
theorem originalLength_quotient_eq_ringEquivSelf
    {A B : Type*} [CommRing A] [CommRing B]
    (J : Ideal A) (e : (A ⧸ J) ≃+* B) :
    Module.length A (A ⧸ J) = Module.length B B := by
  exact (originalLength_quotient_eq_self J).trans
    (originalRingEquiv_selfLength_eq e)

end ArithCoh.Faltings.Calculus
