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

theorem verticalNativeCancellation_section_coordinate
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x)
    (a : Γ(immersionIdealSheaf (originalVerticalComponentImmersion C p
      ((actualLines% actualRRVerticalPlace) C p hp)
      ((actualLines% actualRRVerticalPlace_image) C p hp)), W))
    (b : Γ(((nativePairing% cNative) C hregular hdim p hp N hN).invGF, W)) :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    (c.A x).e W hW (c.tensorInvGFIso.hom.app W
      (sheafTensorSection _ _ W (a ⊗ₜ[Γ(C.X, W)] b))) =
        (c.B x).e W hW a *
          chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW b := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let hg : ∀ i j, c.cocF.transition i j = c.cocG.transition i j *
      (productChartCocycle (cocycleInv c.cocG) c.cocF).transition i j := by
    intro i j
    change _ = c.cocG.transition i j *
      ((cocycleInv c.cocG).transition i j * c.cocF.transition i j)
    rw [← mul_assoc, cocycle_mul_inv_transition c.cocG, one_mul]
  change (c.A x).e W hW
    ((lineFrameIso c.U c.A c.iSup_eq_top).hom.app W
      ((chartTensorIso (g := c.cocG)
        (g' := productChartCocycle (cocycleInv c.cocG) c.cocF) hg c.iSup_eq_top).hom.app W
        ((sheafTensorMap (lineFrameIso c.U c.B c.iSup_eq_top).inv
          (𝟙 c.invGF)).app W (sheafTensorSection _ _ W (a ⊗ₜ[Γ(C.X, W)] b))))) = _
  rw [sheafTensorSection_map]
  change (c.A x).e W hW
    ((lineFrameIso c.U c.A c.iSup_eq_top).hom.app W
      ((chartTensorIso (g := c.cocG)
        (g' := productChartCocycle (cocycleInv c.cocG) c.cocF) hg c.iSup_eq_top).hom.app W
        (sheafTensorSection _ _ W
          ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a ⊗ₜ[Γ(C.X, W)] b)))) = _
  rw [chartTensorIso_section (g := c.cocG)
    (g' := productChartCocycle (cocycleInv c.cocG) c.cocF) hg c.iSup_eq_top W]
  have hhom : (lineFrameIso c.U c.A c.iSup_eq_top).hom =
      lineFrameMap c.U c.A c.iSup_eq_top := rfl
  rw [hhom, lineFrameMap_coordinates c.U c.A c.iSup_eq_top x W hW]
  change resO (le_inf le_rfl hW)
    (((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a).1 x * b.1 x) = _
  rw [map_mul]
  change chartSections c.cocG x hW
    ((lineFrameIso c.U c.B c.iSup_eq_top).inv.app W a) *
      chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW b = _
  rw [lineFrameIso_inv_coordinates]


end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeCancellation_section_coordinate
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
