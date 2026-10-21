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

/-- The fixed inverse identification preserves its OWN original local coordinate. -/
theorem verticalFixedInverseSameFrame_inv_coordinates
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cFixed) C hregular hdim p).U x)
    (t : Γ(lineInverseOfFrames ((nativePairing% cFixed) C hregular hdim p).U
      ((nativePairing% cFixed) C hregular hdim p).B, W)) :
    chartSections (cocycleInv ((nativePairing% cFixed) C hregular hdim p).cocG) x hW
      (((primeInverse% actualRRPrimeSameFrameInverseIso) C hregular hdim p).inv.app W t) =
    chartSections (inverseLineFrameCocycle ((nativePairing% cFixed) C hregular hdim p).U
      ((nativePairing% cFixed) C hregular hdim p).B) x hW t := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_FIXED_COORD: exact coordinate target elaborated"
    h.flush
  let cf := (nativePairing% cFixed) C hregular hdim p
  have hcast (g g' : ChartCocycle cf.U) (h : g = g') (q : Γ(chartModule cf.U g', W)) :
      chartSections g x hW ((eqToIso (congrArg (chartModule cf.U) h)).inv.app W q) =
        chartSections g' x hW q := by
    subst g'
    rfl
  exact hcast _ _ ((primeInverse% actualRRPrimeInverseCocycle_eq) C hregular hdim p) t


end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalFixedInverseSameFrame_inv_coordinates
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
