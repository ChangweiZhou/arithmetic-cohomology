import FaltingsRRVerticalNativeTensorGenerator
import FaltingsRRVerticalNativePositiveTwistIso
import FaltingsRRVerticalNativeInversePairing
import FaltingsRRVerticalLiteralRowFirstApplication
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.SerreLambda.SheafTensorFrameCoordinatesCore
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

/-- Same-carrier normal form of the native-to-fixed positive twist map. -/
theorem verticalNativeFixedPositiveTwist_generator
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x) :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    let n := ((c.A x).e W hW).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hW).symm 1
    let m := (chartSections
      (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1
    (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN).hom.app W m =
      sheafTensorSection ((actualLines% actualRRPrimePositive) C hregular hdim p) N W
        ((verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
          ⊗ₜ[Γ(C.X, W)] n) := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let n := ((c.A x).e W hW).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hW).symm 1
  let m := (chartSections
    (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1
  have hm := verticalNativeInvGTensor_generator C hregular hdim p hp N hN x W hW
  change c.invGTensorIso.hom.app W
    (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n)) = m at hm
  change (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN).hom.app W m =
    sheafTensorSection ((actualLines% actualRRPrimePositive) C hregular hdim p) N W
      ((verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
        ⊗ₜ[Γ(C.X, W)] n)
  rw [← hm]
  have hc := congrArg (fun f => f.app W
    (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n))) c.invGTensorIso.hom_inv_id
  change c.invGTensorIso.inv.app W
    (c.invGTensorIso.hom.app W
      (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n))) =
    sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n) at hc
  change (sheafTensorMap
    (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom (𝟙 N)).app W
      (c.invGTensorIso.inv.app W (c.invGTensorIso.hom.app W
        (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n)))) = _
  rw [hc, sheafTensorSection_map]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedPositiveTwist_generator
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
