import FaltingsRRStalkNamedCompositeTargetReadback

/- Exact measured difference: only the HasPullback Prop witness differs.
The original first map remains opaque, with only its source receiver proof changed.
The existing stalk/kernel family is kept literal before any original primes
are substituted. No new pullback, point, immersion or ideal is constructed. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN originalSchemePullbackWitnessMapStalk_readback"
  err.flush : IO Unit)

/-- Read back the literal stalk-ideal family across equality of two proofs
of the same original pullback-existence proposition. -/
theorem originalSchemePullbackWitnessMapStalk_readback
    {X P Q : Scheme.{0}} (ip : P ⟶ X) (iq : Q ⟶ X)
    (h₀ h₁ : HasPullback ip iq)
    (f : (@pullback Scheme _ P Q X ip iq h₀ : Scheme) ⟶ P)
    (z : (@pullback Scheme _ P Q X ip iq h₀ : Scheme)) (zq : Q)
    (e₀ : iq zq = ip (f z))
    (e₁ : iq zq = ip ((show (@pullback Scheme _ P Q X ip iq h₁ : Scheme) ⟶ P from f) z))
    (J : Ideal (X.presheaf.stalk
      (ip (f z))))
    (h : J = (e₀ ▸ RingHom.ker (iq.stalkMap zq).hom)) :
    (show Ideal (X.presheaf.stalk
        (ip ((show (@pullback Scheme _ P Q X ip iq h₁ : Scheme) ⟶ P from f) z))) from J) =
      (e₁ ▸ RingHom.ker (iq.stalkMap zq).hom) := by
  have hw : h₀ = h₁ := Subsingleton.elim _ _
  cases hw
  have he : e₀ = e₁ := Subsingleton.elim _ _
  cases he
  exact h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "originalSchemePullbackWitnessMapStalk_readback SYNCHRONOUS DECLARATION RETURNED"
  err.flush : IO Unit)

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalSchemePullbackWitnessMapStalk_readback
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalSchemePullbackWitnessMapStalk_readback
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.originalSchemePullbackWitnessMapStalk_readback
  let axioms ← Lean.collectAxioms name
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
