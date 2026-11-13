import FaltingsRRVerticalFixedInverseCoordinates
import FaltingsRRVerticalNativeInverseIso
import FaltingsRRVerticalNativeSameFrameInverse
import FaltingsRRActualPrimeInverseEvaluation
import FaltingsRRVerticalNativeFixedIdealInclusion
import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveTwist
import RequestProject.SerreLambda.LineInverseCoherence
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. An actual pairingToInverseHom application, on the native
common frames and the fixed prime frames. The only ideal map is the original
inclusion-preserving map; no scalar, norm equality, or inverse is supplied. -/
set_option stderrAsMessages false
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "primeInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- Exact original inverse-composite coordinate. The displayed scalar is
computed by the accepted original pairing map, not selected independently. -/
theorem verticalNativeFixedInverseIso_coordinates
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cFixed) C hregular hdim p).U x)
    (b : Γ(((nativePairing% cNative) C hregular hdim p hp N hN).invG, W)) :
    chartSections (cocycleInv ((nativePairing% cFixed) C hregular hdim p).cocG) x hW
      ((verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W b) =
    chartSections (inverseLineFrameCocycle ((nativePairing% cFixed) C hregular hdim p).U
      ((nativePairing% cFixed) C hregular hdim p).B) x hW
      (((nativePairing% nativeFixedInverseMap) C hregular hdim p hp N hN).app W
        ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b)) := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_COMPOSITE_COORD: exact coordinate target elaborated"
    h.flush
  exact verticalFixedInverseSameFrame_inv_coordinates C hregular hdim p x W hW
    (((nativePairing% nativeFixedInverseMap) C hregular hdim p hp N hN).app W
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b))


end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverseIso_coordinates
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
