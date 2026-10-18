module

public import Mathlib.Algebra.Exact
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The original exact-row quotient interface

Extracted from the unchanged exact-row data and actual image-quotient
comparison, with no determinant or arithmetic-geometric imports. The
quotient equivalence uses the original projection over the original ring.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ArithCoh.DRR.InsertionMaps

/-- The actual maps and exactness of a short exact row. -/
structure ExactRow (R : Type*) [CommRing R] (A B C : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] where
  i : A →ₗ[R] B
  q : B →ₗ[R] C
  injective : Function.Injective i
  surjective : Function.Surjective q
  exact : Function.Exact i q


end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A B C : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- The quotient by the image of the ACTUAL injection in a genuine
ExactRow is canonically the ACTUAL original row quotient C.
No quotient splitting or projectivity is used. -/
def ExactRow.imageQuotientEquiv (E : ExactRow R A B C) :
    (B ⧸ LinearMap.range E.i) ≃ₗ[R] C :=
  (Submodule.quotEquivOfEq
    (LinearMap.range E.i) (LinearMap.ker E.q)
    (LinearMap.exact_iff.mp E.exact).symm).trans
      (E.q.quotKerEquivOfSurjective E.surjective)

/-- On actual quotient classes this canonical map is LITERALLY the
original row projection; no independent quotient-lattice scalar. -/
@[simp] theorem ExactRow.imageQuotientEquiv_mk
    (E : ExactRow R A B C) (b : B) :
    E.imageQuotientEquiv
      ((LinearMap.range E.i).mkQ b) = E.q b := rfl

end ArithCoh.DRR.InsertionMaps
