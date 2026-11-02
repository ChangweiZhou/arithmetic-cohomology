import FaltingsRRVerticalNativeNegativeUnitSection

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "unitCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeUnitArrowCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "negativeSection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeNegativeUnitSection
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

#eval IO.eprintln "BEGIN verticalPullbackUnit_one"

/-- The original pullback-unit map sends the original unit section to one.
This is a literal application of its existing adjunction mate. -/
private theorem verticalPullbackUnit_one (σ : K →+* ℂ) (W : C.X.Opens) :
    let f := complexFibreι C σ
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit C.X.ringCatSheaf)).app W (1 : Γ(C.X, W))) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) := by
  let f := complexFibreι C σ
  have h := congrArg
    (fun t : SheafOfModules.unit C.X.ringCatSheaf ⟶
        (Scheme.Modules.pushforward f).obj
          (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) =>
      Scheme.Modules.Hom.app t W (1 : Γ(C.X, W)))
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom)
  rw [Adjunction.homEquiv_unit] at h
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit C.X.ringCatSheaf)).app W (1 : Γ(C.X, W))) = f.app W 1 at h
  exact h.trans (map_one (f.app W).hom)

#eval IO.eprintln "BEGIN verticalNativePositiveUnit_generator"

/-- Actual positive-unit value forced by the native inverse generator
pairing. The multiplier is the original inclusion, not a supplied scalar. -/
theorem verticalNativePositiveUnit_generator (σ : K →+* ℂ)
    (x : C.X) (W : C.X.Opens)
    (hWN : W ≤ ((unitCore% vNative) C hregular hdim p hp N hN).U x)
    (hWF : W ≤ ((unitCore% vFixed) C hregular hdim p).U x)
    (hWE : W ≤ ((unitCore% vEvaluationFrames) C hregular hdim p).U x) :
    let f := complexFibreι C σ
    let c := (unitCore% vNative) C hregular hdim p hp N hN
    let g := ((c.B x).e W hWN).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
    let a : Γ(C.X, W) := (immersionIdealInclusion ((unitCore% vImmersion) C p hp)).app W g
    let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
    ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((unitCore% vPositive) C hregular hdim p)).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) := by
  let f := complexFibreι C σ
  let c := (unitCore% vNative) C hregular hdim p hp N hN
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  let a : Γ(C.X, W) := (immersionIdealInclusion ((unitCore% vImmersion) C p hp)).app W g
  let d := (verticalNativeFixedIdealIso C p hp).hom.app W g
  let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  let A := (unitCore% vNegative) C p
  let P := (unitCore% vPositive) C hregular hdim p
  let e := (unitCore% vEvaluationFrames) C hregular hdim p
  let T := originalTensorPullbackIso f e.U e.A e.B e.iSup_eq_top
  let ev := ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom
  let dσ : Γ((Scheme.Modules.pullback f).obj A, f ⁻¹ᵁ W) := (η.app A).app W d
  let bσ : Γ((Scheme.Modules.pullback f).obj P, f ⁻¹ᵁ W) := (η.app P).app W b
  let z := sheafTensorSection A P W (d ⊗ₜ[Γ(C.X, W)] b)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "UNIT POS: actual fibre-section carriers fixed"
    err.flush
  have hT := originalTensorPullbackIso_unit_tmul f e.U e.A e.B e.iSup_eq_top
    x W hWE d b
  have hTi : T.inv.app (f ⁻¹ᵁ W)
      (sheafTensorSection ((Scheme.Modules.pullback f).obj A)
        ((Scheme.Modules.pullback f).obj P) (f ⁻¹ᵁ W)
        (dσ ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] bσ)) =
      (η.app (sheafTensor A P)).app W z := by
    rw [← hT]
    exact (unitCore% unitArrow_cancel) _ _ T (f ⁻¹ᵁ W) _
  have hev := verticalNativeFixedInverse_generator_pairing C hregular hdim p hp N hN
    x W hWN hWF
  change ev.app W z = (1 : Γ(C.X, W)) at hev
  have hpv := verticalFixedPositiveUnit_pairing C hregular hdim p hp σ
    (f ⁻¹ᵁ W) dσ bσ
  change ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
      ((show Γ(complexFibre C σ, f ⁻¹ᵁ W) from
        ((unitCore% vNegativeUnit) C p hp σ).hom.app (f ⁻¹ᵁ W) dσ) • bσ) =
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map ev).app (f ⁻¹ᵁ W)
        (T.inv.app (f ⁻¹ᵁ W)
          (sheafTensorSection ((Scheme.Modules.pullback f).obj A)
            ((Scheme.Modules.pullback f).obj P) (f ⁻¹ᵁ W)
            (dσ ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] bσ)))) at hpv
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "UNIT POS: original pairing bound before naturality"
    err.flush
  rw [hTi, pullbackUnit_naturality f ev W z, hev,
    verticalPullbackUnit_one C σ W] at hpv
  have hneg := (negativeSection% verticalNativeNegativeUnit_section) C p hp σ W g
  change ((unitCore% vNegativeUnit) C p hp σ).hom.app (f ⁻¹ᵁ W) dσ = f.app W a at hneg
  rw [hneg] at hpv
  have hsm := Scheme.Modules.Hom.app_smul (η.app P) a b
  change (η.app P).app W (a • b) = f.app W a • bσ at hsm
  change ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
    ((η.app P).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W))
  rw [hsm]
  exact hpv

run_cmd do
  (← IO.getStderr).putStrLn "UNIT ARROW: positive unit generator declaration boundary reached"
  (← IO.getStderr).flush

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalPullbackUnit_one
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveUnit_generator
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalPullbackUnit_one,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveUnit_generator] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "POSITIVE UNIT GENERATOR PREFIX AUDIT COMPLETE"
