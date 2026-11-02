import FaltingsRRStalkLiteralMotiveTransport

/-! Literal original stalk-Ideal motive. Only two proofs of the SAME point
identity are interchanged abstractly; there is no new geometric equality. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ABSTRACT LITERAL POINT PROOF READBACK"
  err.flush : IO Unit)

/-- Proof irrelevance for the already fixed literal kernel transport. -/
theorem originalSchemeStalkPointProof_readback
    {X Q : Scheme.{0}} (iq : Q ⟶ X)
    {zq : Q} {x : X} (e e' : iq zq = x)
    (J : Ideal (X.presheaf.stalk x))
    (h : J = (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    J = (e' ▸ RingHom.ker (iq.stalkMap zq).hom) := by
  have he : e = e' := Subsingleton.elim _ _
  cases he
  exact h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ABSTRACT LITERAL POINT PROOF READBACK DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkPointProof_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkPointProof_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkPointProof_readback
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
