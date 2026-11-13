import FaltingsRRVerticalNativeGeneratorPairing
import FaltingsRRVerticalNativeOriginalRowFrame
import FaltingsRRVerticalNativePositiveTwistGenerator
import FaltingsRRVerticalFixedPositiveUnitPairing
import RequestProject.Archimedean.OriginalTensorPullbackNormalization
import RequestProject.Archimedean.RankOneTildeTensorNormalization
import Lean.Util.CollectAxioms

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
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
local macro "nativePrefixU%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeFixedIdealPrefix
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Opaque application of an existing isomorphism law before substituting
actual frame objects. No new cancellation premise is introduced. -/
private theorem unitArrow_cancel {X : Scheme} (M N : X.Modules)
    (e : M ≅ N) (W : X.Opens) (s : Γ(M, W)) :
    e.inv.app W (e.hom.app W s) = s :=
  congrArg (fun t => t.app W s) e.hom_inv_id

/-- Evaluate the existing adjunction mate before substituting actual objects. -/
private theorem unitArrow_mate_section {X Y : Scheme} (f : Y ⟶ X)
    (M : X.Modules) (u : (Scheme.Modules.pullback f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (i : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (h : (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M
      (SheafOfModules.unit Y.ringCatSheaf) u = i ≫ structureSheafMap f)
    (W : X.Opens) (a : Γ(M, W)) :
    u.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W a) =
      f.app W (i.app W a) := by
  have hw := congrArg (fun t : M ⟶ (Scheme.Modules.pushforward f).obj
    (SheafOfModules.unit Y.ringCatSheaf) => t.app W a) h
  rw [Adjunction.homEquiv_unit] at hw
  exact hw

/-- Evaluate an existing composition equality before substituting actual objects. -/
private theorem unitArrow_section_comp {X : Scheme} (A B D : X.Modules)
    (j : A ⟶ B) (i : B ⟶ D) (k : A ⟶ D) (h : j ≫ i = k)
    (W : X.Opens) (a : Γ(A, W)) : i.app W (j.app W a) = k.app W a :=
  congrArg (fun t => t.app W a) h

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev vNative := (nativePairing% cNative) C hregular hdim p hp N hN
private abbrev vFixed := (nativePairing% cFixed) C hregular hdim p
private abbrev vNegative := (actualLines% actualRRPrimeNegative) C p
private abbrev vPositive := (actualLines% actualRRPrimePositive) C hregular hdim p
private abbrev vImmersion := originalVerticalComponentImmersion C p
  ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp)
private abbrev vRow := directVerticalOriginalRow C hregular hdim p
  ((actualLines% actualRRVerticalPlace) C p hp)
  ((actualLines% actualRRVerticalPlace_image) C p hp) N hN
private abbrev vTensorFrames := commonFrames (vPositive C hregular hdim p) N
  ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p) hN
private abbrev vEvaluationFrames := commonFrames (vNegative C p) (vPositive C hregular hdim p)
  ((actualLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p)
  ((actualLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
private abbrev vNegativeUnit (σ : K →+* ℂ) :=
  (verticalUnit% actualRRVerticalComplexUnitIso) C p hp σ
private abbrev vPositiveUnit (σ : K →+* ℂ) :=
  (verticalFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ

/-- Exactly the native-to-fixed, tensor-pullback, positive-unit, left-unit
composition specified by the fixed signed-line construction. -/
def verticalNativePositiveComplexIso (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).obj
      (originalRegularModel_verticalPositiveTwist C hregular hdim p
        ((actualLines% actualRRVerticalPlace) C p hp)
        ((actualLines% actualRRVerticalPlace_image) C p hp) N hN) ≅
      (Scheme.Modules.pullback (complexFibreι C σ)).obj N :=
  let c := vTensorFrames C hregular hdim p N hN
  (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN) ≪≫
    originalTensorPullbackIso (complexFibreι C σ) c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso (vPositiveUnit C hregular hdim p hp σ) (Iso.refl _) ≪≫
    sheafTensorLeftUnitIso _

private instance unitArrow_nativeIota_isClosedImmersion :
    IsClosedImmersion ((nativePrefixU% nativeIota) C p hp) :=
  originalVerticalComponent_isClosedImmersion C p
    ((actualLines% actualRRVerticalPlace) C p hp)
    ((actualLines% actualRRVerticalPlace_image) C p hp)

private instance unitArrow_fixedIota_isClosedImmersion :
    IsClosedImmersion ((nativePrefixU% fixedIota) C p) :=
  (actualLines% actualRRPrimeImmersion_isClosedImmersion) C p

/-- Iso-level unfolding of the native/fixed ideal comparison. Comparing the
isomorphisms first keeps the kernel from reducing their hom components. -/
private theorem unitArrow_nativeFixedIdealIso_eq :
    verticalNativeFixedIdealIso C p hp =
    originalClosedImmersion_idealModulesIso ((nativePrefixU% nativeIota) C p hp) ≪≫
      eqToIso (congrArg (fun J : C.X.IdealSheafData => J.toModules)
        ((nativePrefixU% nativeFixedKernel_eq) C p hp)) ≪≫
      (originalClosedImmersion_idealModulesIso ((nativePrefixU% fixedIota) C p)).symm := rfl

/-- Literal inclusion scalar for the original native generator, through
the already-constructed native/fixed inclusion square and negative unit. -/
private theorem verticalNativeNegativeUnit_section (σ : K →+* ℂ)
    (W : C.X.Opens) (g : Γ(immersionIdealSheaf (vImmersion C p hp), W)) :
    let f := complexFibreι C σ
    (vNegativeUnit C p hp σ).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (vNegative C p)).app W
        ((verticalNativeFixedIdealIso C p hp).hom.app W g)) =
      f.app W ((immersionIdealInclusion (vImmersion C p hp)).app W g) := by
  run_tac do
    (← IO.getStderr).putStrLn "UNIT NEG: statement elaborated"
  let f := complexFibreι C σ
  rw [unitArrow_nativeFixedIdealIso_eq]
  have hi := unitArrow_section_comp _ _ _ _ _ _
    (verticalNativeFixedIdealIso_inclusion C p hp) W g
  run_tac do
    (← IO.getStderr).putStrLn "UNIT NEG: inclusion section formed"
  have hm := unitArrow_mate_section f (vNegative C p)
    ((verticalUnit% actualRRVerticalComplexUnitMap) C p σ)
    (immersionIdealInclusion ((actualLines% actualRRPrimeImmersion) C p))
    ((verticalUnit% actualRRVerticalComplexUnitMap_mate) C p σ) W
    ((originalClosedImmersion_idealModulesIso ((nativePrefixU% nativeIota) C p hp) ≪≫
      eqToIso (congrArg (fun J : C.X.IdealSheafData => J.toModules)
        ((nativePrefixU% nativeFixedKernel_eq) C p hp)) ≪≫
      (originalClosedImmersion_idealModulesIso ((nativePrefixU% fixedIota) C p)).symm).hom.app W g)
  run_tac do
    (← IO.getStderr).putStrLn "UNIT NEG: mate section formed"
  exact hm.trans (congrArg (f.app W) hi)

run_cmd do
  (← IO.getStderr).putStrLn "UNIT ARROW: negative unit section declaration boundary reached"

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
      Scheme.Modules.Hom.app (X := C.X) t W (1 : Γ(C.X, W)))
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom)
  rw [Adjunction.homEquiv_unit] at h
  change (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit C.X.ringCatSheaf)).app W (1 : Γ(C.X, W))) = f.app W 1 at h
  exact h.trans (map_one (f.app W).hom)

/-- Actual positive-unit value forced by the native inverse generator
pairing. The multiplier is the original inclusion, not a supplied scalar. -/
theorem verticalNativePositiveUnit_generator (σ : K →+* ℂ)
    (x : C.X) (W : C.X.Opens)
    (hWN : W ≤ (vNative C hregular hdim p hp N hN).U x)
    (hWF : W ≤ (vFixed C hregular hdim p).U x)
    (hWE : W ≤ (vEvaluationFrames C hregular hdim p).U x) :
    let f := complexFibreι C σ
    let c := vNative C hregular hdim p hp N hN
    let g := ((c.B x).e W hWN).symm 1
    let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
    let a : Γ(C.X, W) := (immersionIdealInclusion (vImmersion C p hp)).app W g
    let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
    (vPositiveUnit C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (vPositive C hregular hdim p)).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) := by
  let f := complexFibreι C σ
  let c := vNative C hregular hdim p hp N hN
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  let a : Γ(C.X, W) := (immersionIdealInclusion (vImmersion C p hp)).app W g
  let d := (verticalNativeFixedIdealIso C p hp).hom.app W g
  let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
  let A := vNegative C p
  let P := vPositive C hregular hdim p
  let e := vEvaluationFrames C hregular hdim p
  let T := originalTensorPullbackIso f e.U e.A e.B e.iSup_eq_top
  let ev := ((actualLines% actualRRPrimeNegativePositiveIso) C hregular hdim p).hom
  let dσ := (η.app A).app W d
  let bσ := (η.app P).app W b
  let z := sheafTensorSection A P W (d ⊗ₜ[Γ(C.X, W)] b)
  have hT := originalTensorPullbackIso_unit_tmul f e.U e.A e.B e.iSup_eq_top
    x W hWE d b
  have hTi : T.inv.app (f ⁻¹ᵁ W)
      (sheafTensorSection ((Scheme.Modules.pullback f).obj A)
        ((Scheme.Modules.pullback f).obj P) (f ⁻¹ᵁ W)
        (dσ ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] bσ)) =
      (η.app (sheafTensor A P)).app W z := by
    rw [← hT]
    exact unitArrow_cancel _ _ T (f ⁻¹ᵁ W) _
  have hev := verticalNativeFixedInverse_generator_pairing C hregular hdim p hp N hN
    x W hWN hWF
  change ev.app W z = (1 : Γ(C.X, W)) at hev
  have hpv := verticalFixedPositiveUnit_pairing C hregular hdim p hp σ
    (f ⁻¹ᵁ W) dσ bσ
  change (vPositiveUnit C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
      ((show Γ(complexFibre C σ, f ⁻¹ᵁ W) from
        (vNegativeUnit C p hp σ).hom.app (f ⁻¹ᵁ W) dσ) •
          (show Γ((Scheme.Modules.pullback f).obj P, f ⁻¹ᵁ W) from bσ)) =
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map ev).app (f ⁻¹ᵁ W)
        (T.inv.app (f ⁻¹ᵁ W)
          (sheafTensorSection ((Scheme.Modules.pullback f).obj A)
            ((Scheme.Modules.pullback f).obj P) (f ⁻¹ᵁ W)
            (dσ ⊗ₜ[Γ(complexFibre C σ, f ⁻¹ᵁ W)] bσ)))) at hpv
  rw [hTi, pullbackUnit_naturality f ev W z, hev,
    verticalPullbackUnit_one C σ W] at hpv
  have hneg := verticalNativeNegativeUnit_section C p hp σ W g
  change (vNegativeUnit C p hp σ).hom.app (f ⁻¹ᵁ W) dσ = f.app W a at hneg
  rw [hneg] at hpv
  have hsm := Scheme.Modules.Hom.app_smul (η.app P) a b
  change (η.app P).app W (a • b) =
    f.app W a • (show Γ((Scheme.Modules.pullback f).obj P, f ⁻¹ᵁ W) from bσ) at hsm
  change (vPositiveUnit C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
    ((η.app P).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W))
  rw [hsm]
  exact hpv

run_cmd do
  (← IO.getStderr).putStrLn "UNIT ARROW: positive unit generator declaration boundary reached"

/-- The literal original row on the native frame, followed by the fixed
complex tensor/unit comparison, returns the same pulled-back frame. -/
theorem verticalNativePositiveComplexIso_row_frame (σ : K →+* ℂ)
    (x : C.X) (W : C.X.Opens)
    (hWN : W ≤ (vNative C hregular hdim p hp N hN).U x)
    (hWF : W ≤ (vFixed C hregular hdim p).U x)
    (hWE : W ≤ (vEvaluationFrames C hregular hdim p).U x)
    (hWT : W ≤ (vTensorFrames C hregular hdim p N hN).U x) :
    let f := complexFibreι C σ
    let c := vNative C hregular hdim p hp N hN
    let n := ((c.A x).e W hWN).symm 1
    ((Scheme.Modules.pullback f).map (vRow C hregular hdim p hp N hN).f ≫
      (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ).hom).app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n := by
  let f := complexFibreι C σ
  let c := vNative C hregular hdim p hp N hN
  let n := ((c.A x).e W hWN).symm 1
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  let m := (chartSections (productChartCocycle (cocycleInv c.cocG) c.cocF) x hWN).symm 1
  let a : Γ(C.X, W) := (immersionIdealInclusion (vImmersion C p hp)).app W g
  let b := (verticalNativeFixedInverseIso C hregular hdim p hp N hN).hom.app W q
  let P := vPositive C hregular hdim p
  let S := vRow C hregular hdim p hp N hN
  let J := verticalNativeFixedPositiveTwistIso C hregular hdim p hp N hN
  let t := vTensorFrames C hregular hdim p N hN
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
  change (vPositiveUnit C hregular hdim p hp σ).hom.app (f ⁻¹ᵁ W)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app P).app W (a • b)) = (1 : Γ(complexFibre C σ, f ⁻¹ᵁ W)) at hpv
  change (sheafTensorLeftUnitIso NP).hom.app (f ⁻¹ᵁ W)
    ((sheafTensorMap (vPositiveUnit C hregular hdim p hp σ).hom (𝟙 NP)).app (f ⁻¹ᵁ W)
      (T.hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
          (((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W)
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n))))) = ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n
  have e1 : ((Scheme.Modules.pullback f).map S.f).app (f ⁻¹ᵁ W) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app S.X₂).app W (S.f.app W n) :=
    pullbackUnit_naturality (F := N) (G := S.X₂) f S.f W n
  have e2 : ((Scheme.Modules.pullback f).map J.hom).app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app S.X₂).app W (S.f.app W n)) = ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor P N)).app W (J.hom.app W (S.f.app W n)) :=
    pullbackUnit_naturality (F := S.X₂) (G := sheafTensor P N) f J.hom W (S.f.app W n)
  have e3 : T.hom.app (f ⁻¹ᵁ W) (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor P N)).app W (sheafTensorSection P N W ((a • b) ⊗ₜ[Γ(C.X, W)] n))) = _ :=
    originalTensorPullbackIso_unit_tmul f t.U t.A t.B t.iSup_eq_top x W hWT (a • b) n
  rw [e1, e2, hJN, e3, sheafTensorSection_map, hpv]
  exact (ArithCoh.Archimedean.RankOneTildeTensorComparison.leftUnit_section
    NP (f ⁻¹ᵁ W) 1 (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app W n)).trans (one_smul _ _)

run_cmd do
  (← IO.getStderr).putStrLn "UNIT ARROW: row frame declaration boundary reached"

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
  let c := vNative C hregular hdim p hp N hN
  let d := vFixed C hregular hdim p
  let e := vEvaluationFrames C hregular hdim p
  let t := vTensorFrames C hregular hdim p N hN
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
  change ((Scheme.Modules.pullback f).map (vRow C hregular hdim p hp N hN).f ≫
    (verticalNativePositiveComplexIso C hregular hdim p hp N hN σ).hom).app (f ⁻¹ᵁ R x)
      ((adj.unit.app N).app (R x) (E.hom.app (R x) s)) =
    (adj.unit.app N).app (R x) (E.hom.app (R x) s)
  rw [hs]
  exact verticalNativePositiveComplexIso_row_frame C hregular hdim p hp N hN
    σ x (R x) (hRN x) (hRF x) (hRE x) (hRT x)

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveUnit_generator,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso_row_frame,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativePositiveComplexIso_row] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
