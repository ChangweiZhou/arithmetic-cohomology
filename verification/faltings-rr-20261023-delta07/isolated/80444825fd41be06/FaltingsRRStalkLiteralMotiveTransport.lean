import FaltingsRRStalkDependentTransportReadback

/- The accepted dependent equality transport, with its type specialized on
abstract schemes before any original geometric receiver is substituted. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ABSTRACT LITERAL SCHEME STALK TRANSPORT"
  err.flush : IO Unit)

/-- Literal stalk-Ideal and kernel family: no parameter-F lambda remains in
the exported transport motive. This is the existing dependent transport law. -/
theorem originalSchemeStalkTransport_readback
    {X Q : Scheme.{0}} (iq : Q ⟶ X)
    {zq zq' : Q} {x : X} (hpoint : zq = zq')
    (e : iq zq = x) (e' : iq zq' = x)
    (I : Ideal (X.presheaf.stalk (iq zq)))
    (hI : I = RingHom.ker (iq.stalkMap zq).hom) :
    (e ▸ I) = (e' ▸ RingHom.ker (iq.stalkMap zq').hom) := by
  exact originalDependentTransport_readback
    (fun t => iq t) (fun y => Ideal (X.presheaf.stalk y))
    hpoint e e' I (fun t => RingHom.ker (iq.stalkMap t).hom) hI

#eval (do
  let err ← IO.getStderr
  err.putStrLn "ABSTRACT LITERAL SCHEME STALK TRANSPORT DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkTransport_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkTransport_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeStalkTransport_readback
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
