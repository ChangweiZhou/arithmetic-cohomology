import FaltingsRROriginalIdealSerrePairingNaturality
import FaltingsRRActualAdjunctionSupportedProduct
import FaltingsRROriginalUnitH0Readback
import RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! SOURCE ONLY / UNCOMPILED. The first product--trace square uses the
actual global function determined by original H0(O), its genuine action on
the independently defined geometric Serre target, and the fixed original
unit. The action is not defined through the pairing. All private lemmas
below are local to this single original O -> O application. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.SheafCoh ArithCoh.TwistGeneration
open ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct nonZeroDivisors
local macro "unitProductIdeal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalIdealSerrePairingNaturality
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitProductScalarHomotopy%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualConeScalarExtension
    `ArithCoh.Faltings.RiemannRochConstruction.originalConeScalarExtensionHomotopy)
local elab "arithmeticPointH0" : term => do
  let env ← Lean.getEnv
  let n := `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPointH0
  let p := Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange n
  Lean.Elab.Term.elabTerm (Lean.mkIdent (if env.contains p then p else n)) none
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Multiplication by a genuine top section, with its actual restrictions. -/
private def unitProductMulHom {X : Scheme.{0}} (N : X.Modules)
    (s : Γ(X, ⊤)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    N ⟶ N :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ⟨{ app := fun U => ModuleCat.ofHom
        ((baseSec (RingHom.id Γ(X, ⊤)) U.unop s) • (LinearMap.id :
          N.val.obj U →ₗ[Γ(X, U.unop)] N.val.obj U))
     naturality := fun {U V} i => by
       ext x
       have h := Scheme.Modules.map_smul N i.unop
         (baseSec (RingHom.id Γ(X, ⊤)) U.unop s) x
       rw [resO_map, resO_baseSec] at h
       exact h.symm }⟩

private theorem unitProductMulHom_app {X : Scheme.{0}} (N : X.Modules)
    (s : Γ(X, ⊤)) (W : X.Opens) (x : Γ(N, W)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (unitProductMulHom N s).app W x = resO le_top s • x :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

private theorem unitProductMulHom_forget {X : Scheme.{0}} (N : X.Modules)
    (s : Γ(X, ⊤)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (moduleSheafToAb X).map (unitProductMulHom N s) =
      baseAct (RingHom.id Γ(X, ⊤)) N s := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Sheaf.hom_ext
  ext U x
  rfl

/-- Pullback preserves this actual section multiplication. The proof uses
only the original adjunction unit and its section linearity. -/
private theorem unitProductMulHom_pullback {X Y : Scheme.{0}} (f : X ⟶ Y)
    (N : Y.Modules) (s : Γ(Y, ⊤)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (Scheme.Modules.pullback f).map (unitProductMulHom N s) =
      unitProductMulHom ((Scheme.Modules.pullback f).obj N) (f.appTop s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv N ((Scheme.Modules.pullback f).obj N)).injective
  simp only [Adjunction.homEquiv_unit]
  change adj.unit.app N ≫ (Scheme.Modules.pushforward f).map
      ((Scheme.Modules.pullback f).map (unitProductMulHom N s)) =
    adj.unit.app N ≫ (Scheme.Modules.pushforward f).map
      (unitProductMulHom ((Scheme.Modules.pullback f).obj N) (f.appTop s))
  rw [← adj.unit.naturality]
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  change (adj.unit.app N).app W (resO le_top s • x) =
    resO le_top (f.appTop s) • (adj.unit.app N).app W x
  have hlin := Scheme.Modules.Hom.app_smul (adj.unit.app N) (resO le_top s) x
  change (adj.unit.app N).app W (resO le_top s • x) =
    f.app W (resO le_top s) • (adj.unit.app N).app W x at hlin
  rw [hlin]
  have hr := ConcreteCategory.congr_hom
    (f.naturality (homOfLE (show W ≤ ⊤ from le_top)).op) s
  change f.app W (resO le_top s) = resO le_top (f.appTop s) at hr
  rw [hr]

section OriginalUnit
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "SO" => arithmeticSerreTarget C O hO
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "Xσ" => complexFibre C₀ σ
local notation "jσ" => complexFibreι C₀ σ
local notation "PB" => Scheme.Modules.pullback jσ
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "H[" L "," q "]" => HR φ (complexLine C₀ σ L) q

/-- The actual contravariant target map of an O-endomorphism given by a
section has the same coefficient, not its negative or reciprocal. -/
private theorem unitProductTargetMap (s : Γ(C.X, ⊤)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticSerreTargetMap C hO hO (unitProductMulHom O s) =
      unitProductMulHom SO s := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Scheme.Modules.hom_ext
  intro W
  ext z
  apply (Scheme.Modules.isSheaf SO).section_ext
  intro x hx
  have hxcover : x ∈ ⨆ t, serreTargetCover C O hO t := by
    rw [serreTargetCover_covers]
    trivial
  obtain ⟨t, ht⟩ := Opens.mem_iSup.mp hxcover
  refine ⟨W ⊓ serreTargetCover C O hO t, inf_le_left, ⟨hx, ht⟩, ?_⟩
  simp only [← serreModuleHom_restrict]
  apply ((serreTargetCoordinates C O hO t).e _ inf_le_right).injective
  rcases t with ⟨j, a, y⟩
  rw [arithmeticSerreTargetMap_coordinates C hO hO
    (unitProductMulHom O s) j a y y _ inf_le_right inf_le_right]
  simp only [unitProductMulHom_app, map_smul,
    LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

local notation "M" => commonCechFiniteModel C₀ O hO
local notation "N" => arithmeticSerreTargetFiniteModel C O hO
local notation "eO₀" => originalRRFiniteModelPointH0 C₀ O hO M σ
local notation "eSO₁" => originalRRFiniteModelPointH1 C₀ SO hSO N σ

/-- Existing S6 naturality, only for the original structure-module
endomorphism needed here. Chosen trace/model comparisons are canceled by
the already proved original augmentation helpers. -/
private theorem unitProductPairing_naturality (u : O ⟶ O)
    (z : H[SO,1]) (b : H[O,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerrePairing0 C O hO σ
      (cohomologyLinearMap φ ((PB).map (arithmeticSerreTargetMap C hO hO u)) 1 z) b =
    originalPointSerrePairing0 C O hO σ z
      (cohomologyLinearMap φ ((PB).map u) 0 b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let F := commonCechSourceModelMap C₀ u M M
  let G := arithmeticSerreTargetModelMap C O O hO hO u N N
  let T := arithmeticSerreGeometricModelTrace C O hO M N
  let Fσ := originalComplexConeHom (K := K) F
  let Gσ := originalComplexConeHom (K := K) G
  let Tσ := originalComplexConeHom (K := K) T
  let DFσ := originalComplexConeHom (K := K) (dualHom F)
  have hT : Nonempty (TwoTermHomotopy (Tσ.comp Gσ) (DFσ.comp Tσ)) := by
    let H := (arithmeticSerreGeometricModelTrace_naturality
      C O O hO hO u M M N N).some
    let HK := (unitProductScalarHomotopy%) (F := K) H
    let HC := (unitProductScalarHomotopy%) (F := ℂ) HK
    exact ⟨by simpa only [Tσ, Gσ, DFσ, T, G, F, originalComplexConeHom,
      originalConeScalarExtensionHom, TwoTermHom.comp, LinearMap.baseChange_comp] using HC⟩
  obtain ⟨z, rfl⟩ := (eSO₁).surjective z
  obtain ⟨b, rfl⟩ := (eO₀).surjective b
  rw [← (unitProductIdeal% idealSerreModelPointH1_naturality)
      C₀ SO SO hSO hSO (arithmeticSerreTargetMap C hO hO u) N N σ,
    ← (unitProductIdeal% idealSerreModelPointH0_naturality) C₀ O O hO hO u M M σ]
  change originalComplexDualH1 σ (M).d
      ((originalS3BComplexTrace C O hO σ).H1map
        ((eSO₁).symm (eSO₁ (Gσ.H1map z)))) ((eO₀).symm (eO₀ b)) =
    originalComplexDualH1 σ (M).d
      ((originalS3BComplexTrace C O hO σ).H1map ((eSO₁).symm (eSO₁ z)))
        ((eO₀).symm (eO₀ (Fσ.H0map b)))
  simp only [LinearEquiv.symm_apply_apply]
  rw [← (unitProductIdeal% idealSerreGeometricTrace_H1) C O hO σ,
    ← (unitProductIdeal% idealSerreGeometricTrace_H1) C O hO σ]
  have h := LinearMap.congr_fun (H1map_eq_of_homotopy hT.some) z
  simp only [TwoTermHom.H1map_comp, LinearMap.comp_apply] at h
  rw [h]
  exact originalComplexDualH1_dualHom_evaluation σ F (Tσ.H1map z) b

/-- The genuine global function belonging to an original H0(O) class.
The canonical pullback-unit map is part of this definition. -/
def originalAdjunctionGlobalFunction (b : H[O,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Γ(Xσ, ⊤) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (pullbackUnitIso' jσ).hom.app ⊤
    ((H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤) b)

/-- Genuine global-function multiplication on the ORIGINAL geometric
Serre target. This definition does not mention Serre evaluation or trace. -/
def originalAdjunctionGlobalFunctionH1 (b : H[O,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H[SO,1] →ₗ[ℂ] H[SO,1] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  cohomologyLinearMap φ
    (unitProductMulHom (complexLine C₀ σ SO) (originalAdjunctionGlobalFunction C σ b)) 1

/-- The fixed original unit is the trace normalization. -/
def originalPointUnitSerreTrace :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H[SO,1] →ₗ[ℂ] ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (LinearMap.applyₗ (originalAdjunctionPointUnitH0 C σ)).comp
    (originalPointSerrePairing0 C O hO σ).toLinearMap

private theorem unitProductFunction_zero :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunction C σ 0 = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalAdjunctionGlobalFunction, map_zero]

private theorem unitProductFunction_add (b b' : H[O,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunction C σ (b + b') =
      originalAdjunctionGlobalFunction C σ b + originalAdjunctionGlobalFunction C σ b' := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalAdjunctionGlobalFunction, map_add]

private theorem unitProductFunction_smul (c : ℂ) (b : H[O,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunction C σ (c • b) =
      φ c * originalAdjunctionGlobalFunction C σ b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalAdjunctionGlobalFunction
  change (pullbackUnitIso' jσ).hom.app ⊤
      (H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤
        (H'map (baseAct φ (complexLine C₀ σ O) c) 0 ⊤ b)) = _
  rw [H'map_apply, H0AddEquiv_comp_mk₀, baseAct_app,
    Scheme.Modules.Hom.app_smul]
  simp only [baseSec, resO_refl, smul_eq_mul]

private theorem unitProductH1_asAct (b : H[O,0]) (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunctionH1 C σ b z =
      H'map (baseAct (RingHom.id Γ(Xσ, ⊤)) (complexLine C₀ σ SO)
        (originalAdjunctionGlobalFunction C σ b)) 1 ⊤ z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change H'map ((moduleSheafToAb Xσ).map
    (unitProductMulHom (complexLine C₀ σ SO)
      (originalAdjunctionGlobalFunction C σ b))) 1 ⊤ z = _
  rw [unitProductMulHom_forget]

private theorem unitProductH1_zero (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunctionH1 C σ 0 z = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [unitProductH1_asAct, unitProductFunction_zero]
  change H'map ((baseAction (RingHom.id Γ(Xσ, ⊤))
    (complexLine C₀ σ SO)).act 0) 1 ⊤ z = 0
  rw [SheafRAction.act_zero, H'map_zero]

private theorem unitProductH1_add (b b' : H[O,0]) (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunctionH1 C σ (b + b') z =
      originalAdjunctionGlobalFunctionH1 C σ b z +
        originalAdjunctionGlobalFunctionH1 C σ b' z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [unitProductH1_asAct, unitProductFunction_add]
  exact (congrArg (fun u => H'map u 1 ⊤ z)
    ((baseAction (RingHom.id Γ(Xσ, ⊤)) (complexLine C₀ σ SO)).act_add
      (originalAdjunctionGlobalFunction C σ b)
      (originalAdjunctionGlobalFunction C σ b'))).trans (H'map_add _ _ _ _ _)

private theorem unitProductH1_smul (c : ℂ) (b : H[O,0]) (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunctionH1 C σ (c • b) z =
      c • originalAdjunctionGlobalFunctionH1 C σ b z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [unitProductH1_asAct, unitProductFunction_smul]
  change H'map ((baseAction (RingHom.id Γ(Xσ, ⊤))
      (complexLine C₀ σ SO)).act
        (φ c * originalAdjunctionGlobalFunction C σ b)) 1 ⊤ z =
    H'map (baseAct φ (complexLine C₀ σ SO) c) 1 ⊤
      (H'map (baseAct (RingHom.id Γ(Xσ, ⊤)) (complexLine C₀ σ SO)
        (originalAdjunctionGlobalFunction C σ b)) 1 ⊤ z)
  simpa only [SheafRAction.act_mul, H'map_comp]

/-- Arithmetic classes have exactly the pulled-back original coefficient;
this reads back the existing scalar-extension map, rather than choosing a
new H0 comparison. -/
private theorem unitProductFunction_one_tmul
    (b : HR (baseHom C.f) O 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionGlobalFunction C σ
      (arithmeticPointH0 C₀ σ O hO (1 ⊗ₜ[𝓞 K] b)) =
    (jσ).appTop (H0AddEquiv (modAb O) ⊤ b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalAdjunctionGlobalFunction
  rw [originalArithmeticPointH0_section]
  exact pullbackUnitIso_unit_top jσ (H0AddEquiv (modAb O) ⊤ b)

/-- Genuine multiplication sends the fixed ORIGINAL unit to the given
arithmetic class. Both canonical unit maps and the adjunction unit remain
literal throughout the readback. -/
private theorem unitProductH0_unit (b : HR (baseHom C.f) O 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    cohomologyLinearMap φ
      ((PB).map (unitProductMulHom O (H0AddEquiv (modAb O) ⊤ b))) 0
      (originalAdjunctionPointUnitH0 C σ) =
    arithmeticPointH0 C₀ σ O hO (1 ⊗ₜ[𝓞 K] b) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤).injective
  change H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤
      (H'map ((moduleSheafToAb Xσ).map
        ((PB).map (unitProductMulHom O (H0AddEquiv (modAb O) ⊤ b)))) 0 ⊤
          (originalAdjunctionPointUnitH0 C σ)) = _
  rw [H'map_apply, H0AddEquiv_comp_mk₀, originalArithmeticPointH0_section]
  change ((PB).map (unitProductMulHom O (H0AddEquiv (modAb O) ⊤ b))).app ⊤
    (H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤
      ((H0AddEquiv (modAb (complexLine C₀ σ O)) ⊤).symm
        ((pullbackUnitIso jσ).inv.app ⊤ (1 : Γ(Xσ, ⊤))))) = _
  rw [AddEquiv.apply_symm_apply, pullbackUnitIso_inv_top_one, pullbackMap_unit_top,
    unitProductMulHom_app]
  simp only [resO_refl, smul_eq_mul, mul_one]

private theorem unitProductTrace_one_tmul
    (b : HR (baseHom C.f) O 0) (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointUnitSerreTrace C σ
      (originalAdjunctionGlobalFunctionH1 C σ
        (arithmeticPointH0 C₀ σ O hO (1 ⊗ₜ[𝓞 K] b)) z) =
    originalPointSerrePairing0 C O hO σ z
      (arithmeticPointH0 C₀ σ O hO (1 ⊗ₜ[𝓞 K] b)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := unitProductPairing_naturality C σ
    (unitProductMulHom O (H0AddEquiv (modAb O) ⊤ b)) z
    (originalAdjunctionPointUnitH0 C σ)
  rw [unitProductH0_unit, unitProductTargetMap, unitProductMulHom_pullback] at h
  change originalPointSerrePairing0 C O hO σ
    (cohomologyLinearMap φ
      (unitProductMulHom (complexLine C₀ σ SO)
        (originalAdjunctionGlobalFunction C σ
          (arithmeticPointH0 C₀ σ O hO (1 ⊗ₜ[𝓞 K] b)))) 1 z)
    (originalAdjunctionPointUnitH0 C σ) = _
  rw [unitProductFunction_one_tmul]
  exact h

/-- FIRST product--trace boundary square for every original complex global
function. The extension from arithmetic classes is bilinear tensor induction
through the existing surjective arithmeticPointH0, not an assertion that
all global functions are constant. No scalar-action or naturality premise
is supplied by the caller. -/
theorem originalPointUnitSerreTrace_globalFunction
    (b : H[O,0]) (z : H[SO,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointUnitSerreTrace C σ
      (originalAdjunctionGlobalFunctionH1 C σ b z) =
    originalPointSerrePairing0 C O hO σ z b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b, rfl⟩ := (arithmeticPointH0 C₀ σ O hO).surjective b
  induction b using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero, unitProductH1_zero]
  | add b b' hb hb' =>
      simp only [map_add, unitProductH1_add, hb, hb']
  | tmul c b =>
      have ht := TensorProduct.tmul_eq_smul_one_tmul (R := 𝓞 K) c b
      simp only [ht, map_smul, unitProductH1_smul, unitProductTrace_one_tmul]

end OriginalUnit
end ArithCoh.Faltings.RiemannRochConstruction
