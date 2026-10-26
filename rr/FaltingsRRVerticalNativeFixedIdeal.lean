import FaltingsRRVerticalNativeIdealInferred
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_ALIAS: import complete"
  err.flush

/- Exact inclusion connection of the checked ORIGINAL three-factor ideal map.
The earlier whole-source candidate is preserved separately; its large proof
is not replayed. No inverse, norm, or map compatibility is assumed. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePrefix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeFixedIdealPrefix
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativeInferred%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealInferred
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_ALIAS: binders complete; next is inferred alias"
  err.flush
/-- Exact checked original map, with its already-checked type inferred. -/
def verticalNativeFixedIdealIso :=
  (nativeInferred% nativeFixedIdealIsoExactType) C p hp
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_ALIAS: inferred original map complete"
  err.flush
end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedIdealIso
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
