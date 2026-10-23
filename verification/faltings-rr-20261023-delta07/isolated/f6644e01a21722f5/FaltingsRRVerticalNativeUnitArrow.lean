import FaltingsRRVerticalNativePositiveUnitGenerator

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

local macro "idealHomReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

#eval IO.eprintln "BEGIN verticalNativePositiveComplexIso_row_frame"

/-- The literal original row on the native frame, followed by the fixed
complex tensor/unit comparison, returns the same pulled-back frame. -/
theorem verticalNativePositiveComplexIso_row_frame (σ : K →+* ℂ)
    (x : C.X) (W : C.X.Opens)
    (hWN : W ≤ ((unitCore% vNative) C hregular hdim p hp N hN).U x)
    (hWF : W ≤ ((unitCore% vFixed) C hregular hdim p).U x)
    (hWE : W ≤ ((unitCore% vEvaluationFrames) C hregular hdim p).U x)
    (hWT : W ≤ ((unitCore% vTensorFrames) C hregular hdim p N hN).U x) :
    let f := complexFibreι C σ
    let c := (unitCore% vNative) C hregular hdim p hp N hN
    let n := ((c.A x).e W hWN).symm 1
    ((Scheme.Modules.pullback f).map ((unitCore% vRow) C hregular hdim p hp N hN).f ≫
      (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ).hom).app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n := by
  let f := complexFibreι C σ
  let c := (unitCore% vNative) C hregular hdim p hp N hN
  let n := ((c.A x).e W hWN).symm 1
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  let m := (chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hWN).symm 1
  let a : Γ(C.X, W) := (immersionIdealInclusion ((unitCore% vImmersion) C p hp)).app W g
  let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
  let P := (unitCore% vPositive) C hregular hdim p
  let S := (unitCore% vRow) C hregular hdim p hp N hN
  let J := verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  let t := (unitCore% vTensorFrames) C hregular hdim p N hN
  let T := originalTensorPullbackIso f t.U t.A t.B t.iSup_eq_top
  let NP := (Scheme.Modules.pullback f).obj N
  have hr := verticalNativeOriginalRow_frame C hregular hdim p hp N hN x W hWN
  change S.f.app W n = a • m at hr
  have hj := verticalNativeFixedPositiveTwist_generator C hregular hdim p hp N hN x W hWN
  change J.hom.app W m = sheafTensorSection P N W (b ⊗ₜ[Γ(C.X, W)] n) at hj
  have hJN : J.hom.app W (S.f.app W n) =
      sheafTensorSection P N W ((a • b) ⊗ₜ[Γ(C.X, W)] n) := by
    rw [hr, Scheme.Modules.Hom.app_smul, hj, ← TensorProduct.smul_tmul', map_smul]
  have hpv := verticalNativePositiveUnit_generator C hregular hdim p hp N hN
    σ x W hWN hWF hWE
  change ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
    ((η.app P).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) at hpv
  change (sheafTensorLeftUnitIso NP).hom.app (f ⁻¹ᵁ W)
    ((sheafTensorMap ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom (𝟙 NP)).app (f ⁻¹ᵁ W)
      (T.hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
          (((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
            ((η.app N).app W n))))) = (η.app N).app W n
  have hS : ((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
      ((η.app N).app W n) = (η.app S.X₂).app W (S.f.app W n) :=
    pullbackUnit_naturality f (F := N) (G := S.X₂) S.f W n
  have hJ : ((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
      ((η.app S.X₂).app W (S.f.app W n)) =
      (η.app (sheafTensor P N)).app W (J.hom.app W (S.f.app W n)) :=
    pullbackUnit_naturality f (F := S.X₂) (G := sheafTensor P N)
      J.hom W (S.f.app W n)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "UNIT ROW: both original naturality equalities bound"
    err.flush
  have hSJ : ((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
        ((η.app N).app W n)) =
      (η.app (sheafTensor P N)).app W (J.hom.app W (S.f.app W n)) :=
    (idealHomReadback% mapEquality_compose)
      (fun v : Γ((Scheme.Modules.pullback f).obj S.X₂, f ⁻¹ᵁ W) =>
        ((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W) v) hS hJ
  let pσ : Γ((Scheme.Modules.pullback f).obj P, f ⁻¹ᵁ W) :=
    (η.app P).app W (a • b)
  let nσ : Γ(NP, f ⁻¹ᵁ W) := (η.app N).app W n
  let zσ := sheafTensorSection ((Scheme.Modules.pullback f).obj P) NP (f ⁻¹ᵁ W)
    (pσ ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] nσ)
  have hT0 : T.hom.app (f ⁻¹ᵁ W)
      ((η.app (sheafTensor P N)).app W
        (sheafTensorSection P N W ((a • b) ⊗ₜ[Γ(C.X, W)] n))) = zσ :=
    originalTensorPullbackIso_unit_tmul f t.U t.A t.B t.iSup_eq_top
      x W hWT (a • b) n
  have hT1 : T.hom.app (f ⁻¹ᵁ W)
      ((η.app (sheafTensor P N)).app W (J.hom.app W (S.f.app W n))) = zσ :=
    (idealHomReadback% mapEquality_compose)
      (fun v : Γ(sheafTensor P N, W) =>
        T.hom.app (f ⁻¹ᵁ W) ((η.app (sheafTensor P N)).app W v)) hJN hT0
  have hTensor : T.hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
          ((η.app N).app W n))) = zσ :=
    (idealHomReadback% mapEquality_compose)
      (fun v : Γ((Scheme.Modules.pullback f).obj (sheafTensor P N), f ⁻¹ᵁ W) =>
        T.hom.app (f ⁻¹ᵁ W) v) hSJ hT1
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "UNIT ROW: original tensor comparison pasted"
    err.flush
  let z1 := sheafTensorSection (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)
    NP (f ⁻¹ᵁ W) ((1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] nσ)
  have hMap : (sheafTensorMap ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom
      (𝟙 NP)).app (f ⁻¹ᵁ W) zσ = z1 := by
    have hm := sheafTensorSection_map
      ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom (𝟙 NP) (f ⁻¹ᵁ W) pσ nσ
    change (sheafTensorMap ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom
        (𝟙 NP)).app (f ⁻¹ᵁ W) zσ =
      sheafTensorSection (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) NP
        (f ⁻¹ᵁ W) ((((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app
          (f ⁻¹ᵁ W) pσ) ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] nσ) at hm
    have hps : ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom.app
        (f ⁻¹ᵁ W) pσ = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) := hpv
    exact hm.trans (congrArg (fun r : Γ(complexFibre C σ, f ⁻¹ᵁ W) =>
      sheafTensorSection (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) NP
        (f ⁻¹ᵁ W) (r ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] nσ)) hps)
  have hTensorMap :
      (sheafTensorMap ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom
        (𝟙 NP)).app (f ⁻¹ᵁ W)
        (T.hom.app (f ⁻¹ᵁ W)
          (((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
            (((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
              ((η.app N).app W n)))) = z1 :=
    (idealHomReadback% mapEquality_compose)
      (fun v : Γ(sheafTensor ((Scheme.Modules.pullback f).obj P) NP, f ⁻¹ᵁ W) =>
        (sheafTensorMap ((unitCore% vPositiveUnit) C hregular hdim p hp σ).hom
          (𝟙 NP)).app (f ⁻¹ᵁ W) v) hTensor hMap
  have hUnit : (sheafTensorLeftUnitIso NP).hom.app (f ⁻¹ᵁ W) z1 = nσ :=
    (ArithCoh.Archimedean.RankOneTildeTensorComparison.leftUnit_section
      NP (f ⁻¹ᵁ W) 1 nσ).trans (one_smul _ _)
  exact (idealHomReadback% mapEquality_compose)
    (fun v : Γ(sheafTensor (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) NP,
        f ⁻¹ᵁ W) => (sheafTensorLeftUnitIso NP).hom.app (f ⁻¹ᵁ W) v)
    hTensorMap hUnit

run_cmd do
  (← IO.getStderr).putStrLn "UNIT ARROW: row frame declaration boundary reached"
  (← IO.getStderr).flush

#eval IO.eprintln "BEGIN verticalNativePositiveComplexIso_row"

/-- The original native vertical insertion pulls back to the inverse of
exactly the existing native-to-fixed tensor/unit map, with no scalar premise. -/
theorem verticalNativePositiveComplexIso_row (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).map
      (directVerticalOriginalRow C hregular hdim p
        ((actualLines% actualRRVerticalPlace) C p hp)
        ((actualLines% actualRRVerticalPlace_image) C p hp) N hN).f ≫
      (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ).hom =
    𝟙 ((Scheme.Modules.pullback (complexFibreι C σ)).obj N) := by
  let f := complexFibreι C σ
  let c := (unitCore% vNative) C hregular hdim p hp N hN
  let d := (unitCore% vFixed) C hregular hdim p
  let e := (unitCore% vEvaluationFrames) C hregular hdim p
  let t := (unitCore% vTensorFrames) C hregular hdim p N hN
  let R : C.X → C.X.Opens := fun x => c.U x ⊓ d.U x ⊓ e.U x ⊓ t.U x
  have hRN (x : C.X) : R x ≤ c.U x := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hRF (x : C.X) : R x ≤ d.U x := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hRE (x : C.X) : R x ≤ e.U x := inf_le_left.trans inf_le_right
  have hRT (x : C.X) : R x ≤ t.U x := inf_le_right
  have hR : (⨆ x, R x) = ⊤ :=
    top_unique fun x _ => Opens.mem_iSup.mpr ⟨x, ⟨⟨⟨c.mem x, d.mem x⟩, e.mem x⟩, t.mem x⟩⟩
  let A : ∀ x, ModuleTrivialOn N (R x) := fun x => (c.A x).mono (hRN x)
  let E := lineFrameIso R A hR
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv N ((Scheme.Modules.pullback f).obj N)).injective
  apply (cancel_epi E.hom).1
  refine chartModule_hom_ext (lineFrameCocycle R A) hR ?_
  intro x
  let s := chartUnitFrame (lineFrameCocycle R A) x
  have hs : E.hom.app (R x) s = ((c.A x).e (R x) (hRN x)).symm 1 := by
    apply ((c.A x).e (R x) (hRN x)).injective
    have hc := lineFrameMap_coordinates R A hR x (R x) le_rfl s
    change (c.A x).e (R x) (hRN x) (E.hom.app (R x) s) =
      chartSections (lineFrameCocycle R A) x le_rfl s at hc
    exact hc.trans (by simp only [s, chartUnitFrame, LinearEquiv.apply_symm_apply])
  simp only [Adjunction.homEquiv_unit]
  change ((Scheme.Modules.pullback f).map ((unitCore% vRow) C hregular hdim p hp N hN).f ≫
    (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ).hom).app (f ⁻¹ᵁ R x)
      ((adj.unit.app N).app (R x) (E.hom.app (R x) s)) =
    (adj.unit.app N).app (R x) (E.hom.app (R x) s)
  rw [hs]
  exact verticalNativePositiveComplexIso_row_frame C hregular hdim p hp N hN
    σ x (R x) (hRN x) (hRF x) (hRE x) (hRT x)

#eval IO.eprintln "BODY COMPLETE verticalNativePositiveComplexIso_row"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso_row
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveUnit_generator,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso_row_frame,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso_row] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeUnitArrow"
