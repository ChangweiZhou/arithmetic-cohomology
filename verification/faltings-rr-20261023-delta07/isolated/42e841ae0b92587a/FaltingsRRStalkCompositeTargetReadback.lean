import FaltingsRRStalkLiteralMotiveTransport

/- The original composite-point versus nested-point stalk carrier is reduced
on abstract scheme maps, before substituting the original meeting geometry. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN originalSchemeCompositeStalkTarget_readback"
  err.flush : IO Unit)

/-- Same ideal and kernel readback, with composition application normalized
before actual geometry. The two point equalities differ only as Prop witnesses. -/
theorem originalSchemeCompositeStalkTarget_readback
    {X P Q Z : Scheme.{0}} (f : Z ⟶ P) (ip : P ⟶ X) (iq : Q ⟶ X)
    (z : Z) (zq : Q)
    (e : iq zq = (f ≫ ip) z) (e' : iq zq = ip (f z))
    (J : Ideal (X.presheaf.stalk ((f ≫ ip) z)))
    (h : J = (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    (show Ideal (X.presheaf.stalk (ip (f z))) from J) =
      (e' ▸ RingHom.ker (iq.stalkMap zq).hom) := by
  have he : e = e' := Subsingleton.elim _ _
  cases he
  exact h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "originalSchemeCompositeStalkTarget_readback SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemeCompositeStalkTarget_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemeCompositeStalkTarget_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeCompositeStalkTarget_readback
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
