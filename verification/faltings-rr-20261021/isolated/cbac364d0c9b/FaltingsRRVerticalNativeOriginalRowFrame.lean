import FaltingsRRVerticalNativeCancellationCoordinates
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

/-- The native generator maps by the literal local defining equation.
This fixes the original row arrow, not merely an isomorphism class. -/
theorem verticalNativeOriginalRow_frame
    (x : C.X) (W : C.X.Opens)
    (hW : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x) :
    let c := (nativePairing% cNative) C hregular hdim p hp N hN
    let i := originalVerticalComponentImmersion C p
      ((actualLines% actualRRVerticalPlace) C p hp)
      ((actualLines% actualRRVerticalPlace_image) C p hp)
    let n := ((c.A x).e W hW).symm 1
    let g := ((c.B x).e W hW).symm 1
    let m := (chartSections
      (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1
    (directVerticalOriginalRow C hregular hdim p
      ((actualLines% actualRRVerticalPlace) C p hp)
      ((actualLines% actualRRVerticalPlace_image) C p hp) N hN).f.app W n =
      (show Γ(C.X, W) from (immersionIdealInclusion i).app W g) • m := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let i := originalVerticalComponentImmersion C p
    ((actualLines% actualRRVerticalPlace) C p hp)
    ((actualLines% actualRRVerticalPlace_image) C p hp)
  let M := c.invGF
  let hM := c.invGF_locallyRankOne
  let n := ((c.A x).e W hW).symm 1
  let g := ((c.B x).e W hW).symm 1
  let m := (chartSections
    (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW).symm 1
  let S := directVerticalOriginalRow C hregular hdim p
    ((actualLines% actualRRVerticalPlace) C p hp)
    ((actualLines% actualRRVerticalPlace_image) C p hp) N hN
  have hcancel : c.tensorInvGFIso.hom.app W
      (sheafTensorSection _ _ W (g ⊗ₜ[Γ(C.X, W)] m)) = n := by
    apply ((c.A x).e W hW).injective
    have hc := verticalNativeCancellation_section_coordinate
      C hregular hdim p hp N hN x W hW g m
    change (c.A x).e W hW (c.tensorInvGFIso.hom.app W
      (sheafTensorSection _ _ W (g ⊗ₜ[Γ(C.X, W)] m))) =
      (c.B x).e W hW g *
        chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hW m at hc
    rw [hc]
    simp only [g, m, n, LinearEquiv.apply_symm_apply, one_mul]
  have he : c.tensorInvGFIso.hom ≫ S.f =
      (twistDownIdealTensorIso i M hM).hom ≫
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M) := by
    change c.tensorInvGFIso.hom ≫
      ((c.tensorInvGFIso.inv ≫ (twistDownIdealTensorIso i M hM).hom) ≫
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M)) = _
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hv := congrArg (fun f => f.app W
    (sheafTensorSection _ _ W (g ⊗ₜ[Γ(C.X, W)] m))) he
  change S.f.app W (c.tensorInvGFIso.hom.app W
    (sheafTensorSection _ _ W (g ⊗ₜ[Γ(C.X, W)] m))) = _ at hv
  rw [hcancel] at hv
  exact hv.trans (twistDownIdealTensorIso_section_mul i M hM W g m)

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeOriginalRow_frame
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
