import FaltingsRRVerticalNativeGeneratorEvaluation
import FaltingsRRVerticalNativeInverseEvaluationOnly
import FaltingsRRVerticalNativeInverseCoordinates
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
run_cmd do
  (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: imports complete"
  (← IO.getStderr).flush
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

variable (x : C.X) (W : C.X.Opens)
  (hWN : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x)
  (hWF : W ≤ ((nativePairing% cFixed) C hregular hdim p).U x)
run_cmd do
  (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: binders complete, entering exact target"
  (← IO.getStderr).flush
/-- Readback in the original native pairing coordinate only. -/
theorem verticalNativeGeneratorPairing_native :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    let g := ((c.B x).e W hWN).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
    (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W g
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q) = 1 := by
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: exact target elaborated"
    (← IO.getStderr).flush
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: local native c/g/q complete"
    (← IO.getStderr).flush
  have hc := inverseLineSectionPairing_coordinates c.U c.B c.iSup_eq_top x W hWN g
    ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q)
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: original pairing coordinate applied"
    (← IO.getStderr).flush
  have hq := verticalNativeSameFrameInverseIso_coordinates C hregular hdim p hp N hN
    x W hWN q
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: original same-frame coordinate applied"
    (← IO.getStderr).flush
  change chartSections (inverseLineFrameCocycle c.U c.B) x hWN
    ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q) =
    chartSections (cocycleInv c.cocG) x hWN q at hq
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: same-frame target change complete"
    (← IO.getStderr).flush
  rw [hq] at hc
  run_tac do
    (← IO.getStderr).putStrLn "NATIVE_PAIRING_DIAG: coordinate rewrite complete"
    (← IO.getStderr).flush
  exact hc.trans (by simp only [g, q, LinearEquiv.apply_symm_apply, one_mul])


#print axioms verticalNativeGeneratorPairing_native
end ArithCoh.Faltings.RiemannRochConstruction
