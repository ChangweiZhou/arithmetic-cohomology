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

/-- Local bijectivity is proved from the actual section isomorphism and
both original frame equivalences, not assumed as a new perfectness premise. -/
theorem verticalNativeFixedInverseMap_isIso :
    IsIso ((nativePairing% nativeFixedInverseMap) C hregular hdim p hp N hN) := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "NATIVE_INVERSE_ISO: actual IsIso target elaborated"
    h.flush
  let cn := (nativePairing% cNative) C hregular hdim p hp N hN
  let cf := (nativePairing% cFixed) C hregular hdim p
  let J := verticalNativeFixedIdealIso C p hp
  let b := (nativePairing% nativeFixedSectionPairing) C hregular hdim p hp N hN
  let V : C.X → C.X.Opens := fun x => cn.U x ⊓ cf.U x
  have hV : (⨆ x, V x) = ⊤ := by
    apply top_unique
    intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, cn.mem x, cf.mem x⟩
  apply pairingToInverseHom_isIso b cf.U cf.B V hV id (fun _ => inf_le_right)
  intro x W hW
  let hn : W ≤ cn.U x := hW.trans inf_le_left
  let hf : W ≤ cf.U x := hW.trans inf_le_right
  let jW : Γ((actualLines% actualRRPrimeNegative) C p, W) ≃ₗ[Γ(C.X, W)]
      Γ(immersionIdealSheaf (originalVerticalComponentImmersion C p
        ((actualLines% actualRRVerticalPlace) C p hp)
        ((actualLines% actualRRVerticalPlace_image) C p hp)), W) :=
    ((SheafOfModules.evaluation C.X.ringCatSheaf (op W)).mapIso J.symm).toLinearEquiv
  let e : Γ(C.X, W) ≃ₗ[Γ(C.X, W)] Γ(C.X, W) :=
    ((cf.B x).e W hf).symm.trans (jW.trans ((cn.B x).e W hn))
  let qW := chartSections (inverseLineFrameCocycle cn.U cn.B) x hn
  have he (r : Γ(C.X, W)) : e r = e 1 * r := by
    have h := e.map_smul r (1 : Γ(C.X, W))
    simpa only [smul_eq_mul, mul_one, mul_comm] using h
  have hmap : (fun y => b.app W
      (inversePairingGenerator cf.U cf.B x W hf) y) =
        (fun y => e (qW y)) := by
    funext y
    change (inverseLineSectionPairing cn.U cn.B cn.iSup_eq_top).app W
      (J.inv.app W (inversePairingGenerator cf.U cf.B x W hf)) y = _
    rw [inverseLineSectionPairing_coordinates cn.U cn.B cn.iSup_eq_top x W hn, he]
    rfl
  change Function.Bijective (fun y => b.app W
    (inversePairingGenerator cf.U cf.B x W hf) y)
  rw [hmap]
  exact e.bijective.comp qW.bijective


end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverseMap_isIso
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
