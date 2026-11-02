import FaltingsRRStalkCompositeTargetReadback

/- Retain the readback's named target map as an independent abstract argument.
Only its explicit equality to the original composite is transported here. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN originalSchemeNamedCompositeStalkTarget_readback"
  err.flush : IO Unit)

/-- The input equality remains at exactly i(z), without implicit conversion
to (f≫ip)(z). Transport the named ideal along the given map identity, then use
only the already checked abstract composite-point receiver. -/
theorem originalSchemeNamedCompositeStalkTarget_readback
    {X P Q Z : Scheme.{0}} (f : Z ⟶ P) (ip : P ⟶ X) (iq : Q ⟶ X)
    (i : Z ⟶ X) (hi : i = f ≫ ip) (z : Z) (zq : Q)
    (e : iq zq = i z) (e' : iq zq = ip (f z))
    (J : Ideal (X.presheaf.stalk (i z)))
    (h : J = (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    (show Ideal (X.presheaf.stalk (ip (f z))) from
      (Eq.rec (motive := fun (k : Z ⟶ X) (_ : i = k) =>
        Ideal (X.presheaf.stalk (k z))) J hi :
          Ideal (X.presheaf.stalk ((f ≫ ip) z)))) =
      (e' ▸ RingHom.ker (iq.stalkMap zq).hom) := by
  subst i
  exact originalSchemeCompositeStalkTarget_readback f ip iq z zq e e' J h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "originalSchemeNamedCompositeStalkTarget_readback SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemeNamedCompositeStalkTarget_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemeNamedCompositeStalkTarget_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeNamedCompositeStalkTarget_readback
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
