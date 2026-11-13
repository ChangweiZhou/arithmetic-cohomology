import FaltingsRRVerticalNativeFixedIdeal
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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev cNative := originalRegularModel_verticalCommonFrames
  C hregular hdim p ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp) N hN
private abbrev cFixed := commonFrames
  ((actualLines% actualRRPrimeNegative) C p) ((actualLines% actualRRPrimeNegative) C p)
  ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
private abbrev QNative := lineInverseOfFrames
  (cNative C hregular hdim p hp N hN).U (cNative C hregular hdim p hp N hN).B


run_cmd do
  let h ← IO.getStderr
  h.putStrLn "NATIVE_PAIRING: actual native and fixed frames elaborated"
  h.flush

/-- The native contraction, precomposed by the SAME fixed-to-native ideal map. -/
private def nativeFixedSectionPairing : LineSectionPairing
    ((actualLines% actualRRPrimeNegative) C p)
    (QNative C hregular hdim p hp N hN) where
  app W := ((inverseLineSectionPairing
    (cNative C hregular hdim p hp N hN).U
    (cNative C hregular hdim p hp N hN).B
    (cNative C hregular hdim p hp N hN).iSup_eq_top).app W).comp
      ((verticalNativeFixedIdealIso C p hp).inv.val.app (op W)).hom
  res W W' h x y := by
    change resO h ((inverseLineSectionPairing
      (cNative C hregular hdim p hp N hN).U
      (cNative C hregular hdim p hp N hN).B
      (cNative C hregular hdim p hp N hN).iSup_eq_top).app W
        ((verticalNativeFixedIdealIso C p hp).inv.app W x) y) = _
    rw [(inverseLineSectionPairing _ _ _).res, inverseLineHom_restrict]
    rfl


run_cmd do
  let h ← IO.getStderr
  h.putStrLn "NATIVE_PAIRING: actual original section pairing elaborated"
  h.flush

/-- The existing receiver applied to these literal original pairings. -/
private def nativeFixedInverseMap : QNative C hregular hdim p hp N hN ⟶
    lineInverseOfFrames (cFixed C hregular hdim p).U (cFixed C hregular hdim p).B :=
  pairingToInverseHom (nativeFixedSectionPairing C hregular hdim p hp N hN)
    (cFixed C hregular hdim p).U (cFixed C hregular hdim p).B

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "NATIVE_PAIRING: actual pairingToInverseHom application elaborated"
  h.flush

/-- Exact pairing preservation on ALL original sections. -/
private theorem nativeFixedInverseMap_evaluation (W : C.X.Opens)
    (a : Γ((actualLines% actualRRPrimeNegative) C p, W))
    (b : Γ(QNative C hregular hdim p hp N hN, W)) :
    (inverseLineSectionPairing (cFixed C hregular hdim p).U
      (cFixed C hregular hdim p).B (cFixed C hregular hdim p).iSup_eq_top).app W a
      ((nativeFixedInverseMap C hregular hdim p hp N hN).app W b) =
    (inverseLineSectionPairing (cNative C hregular hdim p hp N hN).U
      (cNative C hregular hdim p hp N hN).B
      (cNative C hregular hdim p hp N hN).iSup_eq_top).app W
        ((verticalNativeFixedIdealIso C p hp).inv.app W a) b :=
  pairingToInverseHom_evaluation
    (nativeFixedSectionPairing C hregular hdim p hp N hN)
    (cFixed C hregular hdim p).U (cFixed C hregular hdim p).B
    (cFixed C hregular hdim p).iSup_eq_top W a b

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.nativeFixedInverseMap,
    ``ArithCoh.Faltings.RiemannRochConstruction.nativeFixedInverseMap_evaluation] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
