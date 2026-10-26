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

/-- The full actual inverse-map evaluation equation. The fixed pairing is
its checked original tensor evaluation, not an independently chosen duality. -/
theorem verticalNativeFixedInverseIso_evaluation
    (x : C.X) (W : C.X.Opens) (hW : W ≤ ((nativePairing% cFixed) C hregular hdim p).U x)
    (a : Γ((actualLines% actualRRPrimeNegative) C p, W))
    (b : Γ(((nativePairing% cNative) C hregular hdim p hp N hN).invG, W)) :
    ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom.app W
      (sheafTensorSection ((actualLines% actualRRPrimeNegative) C p)
        ((actualLines% actualRRPrimePositive) C hregular hdim p) W
        (a ⊗ₜ[Γ(C.X, W)] (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W b)) =
    (inverseLineSectionPairing ((nativePairing% cNative) C hregular hdim p hp N hN).U
      ((nativePairing% cNative) C hregular hdim p hp N hN).B
      ((nativePairing% cNative) C hregular hdim p hp N hN).iSup_eq_top).app W
        ((verticalNativeFixedIdealIso C p hp).inv.app W a)
        ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b) := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_EVAL: exact evaluation target elaborated"
    h.flush
  have h1 := (primeInverse% actualRRPrimeNegativePositiveIso_section_coordinates)
    C hregular hdim p x W hW a
      ((verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W b)
  have h2 := congrArg
    (fun z : Γ(C.X, W) =>
      (((nativePairing% cFixed) C hregular hdim p).B x).e W hW a * z)
    (verticalNativeFixedInverseIso_coordinates C hregular hdim p hp N hN x W hW b)
  have h3 := (inverseLineSectionPairing_coordinates
    ((nativePairing% cFixed) C hregular hdim p).U
    ((nativePairing% cFixed) C hregular hdim p).B
    ((nativePairing% cFixed) C hregular hdim p).iSup_eq_top x W hW a
    (((nativePairing% nativeFixedInverseMap) C hregular hdim p hp N hN).app W
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b))).symm
  have h4 := (nativePairing% nativeFixedInverseMap_evaluation)
    C hregular hdim p hp N hN W a
    ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b)
  exact h1.trans (h2.trans (h3.trans h4))

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverseIso_evaluation
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
