import FaltingsRRVerticalNativeFixedIdealPrefix
import Lean.Util.CollectAxioms

/- SOURCE ONLY. Bisection after the accepted original kernel equality.
The actual three-factor map is inferred, then checked at its exact original
module type separately. No original inverse or metric premise is supplied. -/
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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_ISO_DIAG: accepted prefix imported and exact binders reached"
  err.flush
private def nativeFixedIdealIsoInferred :=
  letI : IsClosedImmersion ((nativePrefix% nativeIota) C p hp) :=
    originalVerticalComponent_isClosedImmersion C p
      ((actualLines% actualRRVerticalPlace) C p hp)
      ((actualLines% actualRRVerticalPlace_image) C p hp)
  letI : IsClosedImmersion ((nativePrefix% fixedIota) C p) :=
    (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p
  originalClosedImmersion_idealModulesIso ((nativePrefix% nativeIota) C p hp) ≪≫
    eqToIso (congrArg (fun J : C.X.IdealSheafData => J.toModules)
      ((nativePrefix% nativeFixedKernel_eq) C p hp)) ≪≫
    (originalClosedImmersion_idealModulesIso ((nativePrefix% fixedIota) C p)).symm

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_DIAG: inferred three-factor original iso complete"
  err.flush

/-- This is separately the exact desired original module type. -/
private def nativeFixedIdealIsoExactType :
    immersionIdealSheaf ((nativePrefix% nativeIota) C p hp) ≅
      (actualLines% actualRRPrimeNegative) C p :=
  nativeFixedIdealIsoInferred C p hp

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_ISO_DIAG: exact original module type complete"
  err.flush

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.nativeFixedIdealIsoInferred,
    ``ArithCoh.Faltings.RiemannRochConstruction.nativeFixedIdealIsoExactType] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
