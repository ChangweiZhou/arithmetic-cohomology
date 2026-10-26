import FaltingsRRActualSignedDivisorLines
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealInclusion
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. The original native vertical ideal and the fixed prime ideal
are compared by their checked equal scheme-theoretic kernels, preserving the
literal inclusions. No inverse metric or determinant norm is an input. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_DIAG: imports and header complete"
  err.flush
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

private abbrev nativeIota := originalVerticalComponentImmersion C p
  ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp)
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_DIAG: nativeIota complete"
  err.flush
private abbrev fixedIota := (actualLines% actualRRPrimeImmersion) C p

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_DIAG: fixedIota complete"
  err.flush
private theorem nativeFixedKernel_eq :
    (nativeIota C p hp).ker = (fixedIota C p).ker :=
  ((actualLines% actualRRPrimeClosureIdeal_eq_verticalKernel) C p hp).symm.trans
    ((actualLines% actualRRPrimeImmersion_kernel) C p).symm

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "NATIVE_DIAG: actual kernel equality complete"
  err.flush
end ArithCoh.Faltings.RiemannRochConstruction
