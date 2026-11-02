import FaltingsRRStalkNamedCompositeTargetReadback

/- The input below is literally the accepted named-map receiver's output,
including its map-identity Eq.rec. Eliminate that cast while schemes and maps
are abstract, so no original readback is checked against a simplified type. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN originalSchemeMapCastStalk_heq"
  err.flush : IO Unit)

/-- Abstract elimination of the exact map-identity cast, retaining the input
proposition verbatim. No map, point or pullback witness is changed. -/
theorem originalSchemeMapCastStalk_heq
    {X P Q Z : Scheme.{0}} (f : Z ⟶ P) (ip : P ⟶ X) (iq : Q ⟶ X)
    (i : Z ⟶ X) (hi : i = f ≫ ip) (z : Z) (zq : Q)
    (e : iq zq = ip (f z))
    (J : Ideal (X.presheaf.stalk (i z)))
    (h : (show Ideal (X.presheaf.stalk (ip (f z))) from
      (Eq.rec (motive := fun (k : Z ⟶ X) (_ : i = k) =>
        Ideal (X.presheaf.stalk (k z))) J hi :
          Ideal (X.presheaf.stalk ((f ≫ ip) z)))) =
      (e ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    HEq J (e ▸ RingHom.ker (iq.stalkMap zq).hom) := by
  subst i
  exact heq_of_eq h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "originalSchemeMapCastStalk_heq SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemeMapCastStalk_heq
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemeMapCastStalk_heq
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemeMapCastStalk_heq
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
