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

/-- The ACTUAL native invGF generator is the tensor of its two original
chart generators under the existing invGTensorIso, not a chosen line iso. -/
theorem verticalNativeInvGTensor_generator
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x) :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    let n := ((c.A x).e W hW).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hW).symm 1
    let m := (chartSections
      (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1
    c.invGTensorIso.hom.app W
      (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n)) = m := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let n := ((c.A x).e W hW).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hW).symm 1
  apply (chartSections
    (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).injective
  change chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW
    ((chartTensorIso (g := cocycleInv c.cocG) (g' := c.cocF)
      (fun _ _ => rfl) c.iSup_eq_top).hom.app W
      ((sheafTensorMap (𝟙 c.invG) (lineFrameIso c.U c.A c.iSup_eq_top).inv).app W
        (sheafTensorSection c.invG N W (q ⊗ₜ[Γ(C.X, W)] n)))) = _
  rw [sheafTensorSection_map]
  change chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW
    ((chartTensorIso (g := cocycleInv c.cocG) (g' := c.cocF)
      (fun _ _ => rfl) c.iSup_eq_top).hom.app W
      (sheafTensorSection _ _ W
        (q ⊗ₜ[Γ(C.X, W)] (lineFrameIso c.U c.A c.iSup_eq_top).inv.app W n))) = _
  rw [chartTensorIso_section (g := cocycleInv c.cocG) (g' := c.cocF)
    (fun _ _ => rfl) c.iSup_eq_top W]
  change resO (le_inf le_rfl hW)
      (q.1 x * ((lineFrameIso c.U c.A c.iSup_eq_top).inv.app W n).1 x) = _
  rw [map_mul]
  change chartSections (cocycleInv c.cocG) x hW q *
    chartSections c.cocF x hW
      ((lineFrameIso c.U c.A c.iSup_eq_top).inv.app W n) = _
  rw [lineFrameIso_inv_coordinates]
  simp only [q, n, LinearEquiv.apply_symm_apply, one_mul]
  change 1 = (chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW)
    ((chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1)
  exact ((chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).apply_symm_apply 1).symm


end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeInvGTensor_generator
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
