import FaltingsRRVerticalNativeInversePairing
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
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The native cocycle inverse equals the existing inverse-line cocycle on
its OWN original frames. This repeats only the exact cocycle equality
application used by the checked fixed-prime comparison. -/
theorem verticalNativeInverseCocycle_eq :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    cocycleInv c.cocG = inverseLineFrameCocycle c.U c.B := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_SAME_FRAME: cocycle equality target elaborated"
    h.flush
  dsimp only
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  have ht : (cocycleInv c.cocG).transition =
      (inverseLineFrameCocycle c.U c.B).transition := by
    funext i j
    exact lineTransition_res (c.B j) (c.B i) (c.U j ⊓ c.U i)
      (c.U i ⊓ c.U j) inf_le_left inf_le_right
      (le_of_eq (inf_comm (c.U i) (c.U j)))
  have hext : ∀ a b : ChartCocycle c.U, a.transition = b.transition → a = b := by
    rintro ⟨a, ha, hca⟩ ⟨b, hb, hcb⟩ h
    cases h
    rfl
  exact hext _ _ ht

def verticalNativeSameFrameInverseIso :
    ((nativePairing% cNative) C hregular hdim p hp N hN).invG ≅ (nativePairing% QNative) C hregular hdim p hp N hN :=
  eqToIso (congrArg (chartModule ((nativePairing% cNative) C hregular hdim p hp N hN).U)
    (verticalNativeInverseCocycle_eq C hregular hdim p hp N hN))


/-- The same-frame equality retains the actual original inverse coefficient. -/
theorem verticalNativeSameFrameInverseIso_coordinates
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x)
    (b : Γ(((nativePairing% cNative) C hregular hdim p hp N hN).invG, W)) :
    chartSections (inverseLineFrameCocycle
      ((nativePairing% cNative) C hregular hdim p hp N hN).U
      ((nativePairing% cNative) C hregular hdim p hp N hN).B) x hW
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W b) =
      chartSections (cocycleInv
        ((nativePairing% cNative) C hregular hdim p hp N hN).cocG) x hW b := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  have hcast (g g' : ChartCocycle c.U) (h : g = g')
      (q : Γ(chartModule c.U g, W)) :
      chartSections g' x hW ((eqToIso (congrArg (chartModule c.U) h)).hom.app W q) =
        chartSections g x hW q := by
    subst g'
    rfl
  exact hcast _ _ (verticalNativeInverseCocycle_eq C hregular hdim p hp N hN) b

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeInverseCocycle_eq,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeSameFrameInverseIso_coordinates] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
