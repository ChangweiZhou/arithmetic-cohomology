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
/-- Readback in the original native pairing coordinate only. -/
theorem verticalNativeGeneratorPairing_native :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    let g := ((c.B x).e W hWN).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
    (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W g
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q) = 1 := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  have hc := inverseLineSectionPairing_coordinates c.U c.B c.iSup_eq_top x W hWN g
    ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q)
  have hq := verticalNativeSameFrameInverseIso_coordinates C hregular hdim p hp N hN
    x W hWN q
  change chartSections (inverseLineFrameCocycle c.U c.B) x hWN
    ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q) =
    chartSections (cocycleInv c.cocG) x hWN q at hq
  rw [hq] at hc
  exact hc.trans (by simp only [g, q, LinearEquiv.apply_symm_apply, one_mul])

/-- The same original fixed evaluation, now with its scalar read back. -/
def verticalNativeFixedInverse_generator_pairing :=
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let J := verticalNativeFixedIdealIso C p hp
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  let hJ : J.inv.app W (J.hom.app W g) = g :=
    congrArg (fun f => f.app W g) J.hom_inv_id
  (verticalNativeGeneratorEvaluation C hregular hdim p hp N hN x W hWN hWF).trans
    ((congrArg (fun z => (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W z
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q)) hJ).trans
      (verticalNativeGeneratorPairing_native C hregular hdim p hp N hN x W hWN))

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeGeneratorPairing_native,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverse_generator_pairing] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
