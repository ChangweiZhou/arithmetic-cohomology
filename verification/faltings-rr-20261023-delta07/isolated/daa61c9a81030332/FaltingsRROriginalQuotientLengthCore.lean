import Mathlib.RingTheory.Length
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact generic declaration cut from the original weighted-length owner.
No horizontal geometry or numerical degree is required by this declaration. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
namespace ArithCoh.Faltings.Calculus

/-- A genuine quotient equivalence preserves length through its surjective
scalar map, without requiring an algebra over any auxiliary field. -/
theorem originalQuotientLength_ringEquiv
    {A B : Type*} [CommRing A] [CommRing B]
    (I : Ideal A) (e : (A ⧸ I) ≃+* B) :
    Module.length A (A ⧸ I) = Module.length B B := by
  let f : A →+* B := e.toRingHom.comp (Ideal.Quotient.mk I)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  letI : RingHomSurjective f := ⟨hf⟩
  let g : (A ⧸ I) →ₛₗ[f] B :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := by
        intro a q
        change e ((Ideal.Quotient.mk I a) * q) =
          e (Ideal.Quotient.mk I a) * e q
        exact e.map_mul _ _ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length,
    Order.krullDim_eq_of_orderIso
      (Submodule.orderIsoMapComapOfBijective g e.bijective)]

end ArithCoh.Faltings.Calculus
#check @ArithCoh.Faltings.Calculus.originalQuotientLength_ringEquiv
#print axioms ArithCoh.Faltings.Calculus.originalQuotientLength_ringEquiv
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.Calculus.originalQuotientLength_ringEquiv
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
