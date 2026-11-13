import FaltingsRROriginalCartierTotalTraceHR
import FaltingsRROriginalCartierTranslatedCone
import RequestProject.SerreLambda.CommonCechH0Naturality
import RequestProject.SerreLambda.ArithmeticSerreModelGeometry

/-! PRIVATE SOURCE / UNCOMPILED. The actual translated Cech degree zero,
flat scalar extension, and original arithmetic H0. Only the original
kernel homology data are used. No chosen functional, trace-dual basis,
replacement H0, or naturality hypothesis enters the maps below. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.PNSerre ArithCoh.PNCoh ArithCoh.Projective ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open scoped TensorProduct nonZeroDivisors
local macro "dualFiniteHR%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalCartierFiniteHR
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "c" => (C.codimension : ℤ)
local notation "PF" => Scheme.Modules.pushforward C.embedding
local notation "e" => ComplexShape.embeddingUpIntGE c
local notation "F" => ModuleCat.extendScalars (algebraMap R ℂ)
local notation "BC" => (F).mapHomologicalComplex (ComplexShape.up ℤ)
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : IsScalarTower R K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : Module.Flat R K := IsLocalization.flat K R⁰
local instance : Module.Flat R ℂ := Module.Flat.trans R K ℂ
local instance : PreservesFiniteLimits F :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- The original sheaf-Cech complex with its actual unsigned translation. -/
def originalCartierTranslatedCech (L : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    CochainComplex (ModuleCat R) ℤ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((serreSheafCechFunctor R C.dimension).obj ((PF).obj L)).extend e

private abbrev cartierCechAction (L : C.X.Modules) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  baseAction (pnBase R C.dimension) ((PF).obj L)
private def cartierTranslatedH0Data (L : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (((BC).obj (originalCartierTranslatedCech C L)).sc c).LeftHomologyData := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change (((originalCartierTranslatedCech C L).sc'
    (c-1) c (c+1)).map F).LeftHomologyData
  exact (HomologicalComplex.extend.leftHomologyData
    ((serreSheafCechFunctor R C.dimension).obj ((PF).obj L)) e
    (i := 0) (j := 0) (k := 1)
    (by simp) (by rfl) (by simp) (by rfl) (by simp)
    (fullCechH0Data (cartierCechAction C L) (pnSys R C.dimension))).map F
private def cartierCyclesToSmart (L : C.X.Modules) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (fullCechTruncationKernelEquiv (cartierCechAction C L) (pnSys R C.dimension)).symm

/-- The exact H0 receiver into the original arithmetic H0 after scalar
extension. It works for the supported quotient as well as the two lines. -/
def originalCartierTranslatedArithmeticH0 (L : C.X.Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((BC).obj (originalCartierTranslatedCech C L)).homology c ≃ₗ[ℂ]
      ℂ ⊗[R] HR (baseHom C.f) L 0 :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cartierTranslatedH0Data C σ L).homologyIso.toLinearEquiv.trans
    (((cartierCyclesToSmart C L).baseChange R ℂ _ _).trans
      ((commonCechTruncationH0 C₀ L).baseChange R ℂ _ _))

private def cartierTranslatedH0MapData {L M : C.X.Modules} (u : L ⟶ M) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) c).map
        ((BC).map (HomologicalComplex.extendMap
          ((serreSheafCechFunctor R C.dimension).map ((PF).map u)) e)))
      (cartierTranslatedH0Data C σ L) (cartierTranslatedH0Data C σ M) where
  φK := (F).map (ModuleCat.ofHom
    ((cartierCyclesToSmart C M).symm.toLinearMap.comp
      (((commonCechTruncationMap C₀ u).H0map).comp
        (cartierCyclesToSmart C L).toLinearMap)))
  φH := (F).map (ModuleCat.ofHom
    ((cartierCyclesToSmart C M).symm.toLinearMap.comp
      (((commonCechTruncationMap C₀ u).H0map).comp
        (cartierCyclesToSmart C L).toLinearMap)))
  commi := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro z x
    simp only [cartierTranslatedH0Data,ShortComplex.LeftHomologyData.map_i,
      HomologicalComplex.extend.leftHomologyData_i,fullCechH0Data,
      ModuleCat.comp_apply,ModuleCat.ExtendScalars.map_tmul,
      HomologicalComplex.extendMap_f,LinearMap.comp_apply,
      cartierCyclesToSmart,fullCechTruncationKernelEquiv,commonCechTruncationMap]
    rfl
  commf' := by
    simp [cartierTranslatedH0Data,ShortComplex.LeftHomologyData.map_f',
      HomologicalComplex.extend.leftHomologyData,fullCechH0Data]
  commπ := by
    simp [cartierTranslatedH0Data,ShortComplex.LeftHomologyData.map_π,
      HomologicalComplex.extend.leftHomologyData_π,fullCechH0Data]

/-- Original H0 naturality, applied to the literal translated Cech arrow. -/
theorem originalCartierTranslatedArithmeticH0_naturality
    {L M : C.X.Modules} (u : L ⟶ M)
    (x : ((BC).obj (originalCartierTranslatedCech C L)).homology c) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierTranslatedArithmeticH0 C σ M
      (homologyMap ((BC).map (HomologicalComplex.extendMap
        ((serreSheafCechFunctor R C.dimension).map ((PF).map u)) e)) c x) =
      (cohomologyLinearMap (baseHom C.f) u 0).baseChange ℂ
        (originalCartierTranslatedArithmeticH0 C σ L x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x) (cartierTranslatedH0MapData C σ u).homologyMap_comm
  change _ = _ at h
  simp only [ModuleCat.comp_apply] at h
  unfold originalCartierTranslatedArithmeticH0
  simp only [LinearEquiv.trans_apply]
  rw [h]
  generalize (cartierTranslatedH0Data C σ L).homologyIso.hom x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierTranslatedH0MapData,ModuleCat.ExtendScalars.map_tmul,
        LinearEquiv.baseChange_tmul,LinearMap.baseChange_tmul,LinearMap.comp_apply,
        LinearEquiv.apply_symm_apply]
      rw [commonCechTruncationH0_naturality]

private def cartierTranslatedModelH0MapData (L : C.X.Modules)
    (M : FiniteProjectiveModel R (commonCechTruncation C₀ L)) :
    ShortComplex.LeftHomologyMapData
      ((shortComplexFunctor (ModuleCat ℂ) (ComplexShape.up ℤ) c).map
        ((BC).map (HomologicalComplex.extendMap (commonCechModelToFull C₀ L M) e)))
      (dualFiniteHR% cartierFiniteH0Data σ M c)
      (cartierTranslatedH0Data C σ L) where
  φK := (F).map (ModuleCat.ofHom
    ((cartierCyclesToSmart C L).symm.toLinearMap.comp M.toC.H0map))
  φH := (F).map (ModuleCat.ofHom
    ((cartierCyclesToSmart C L).symm.toLinearMap.comp M.toC.H0map))
  commi := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    intro z x
    simp only [cartierTranslatedH0Data,dualFiniteHR% cartierFiniteH0Data,
      ShortComplex.LeftHomologyData.map_i,HomologicalComplex.extend.leftHomologyData_i,
      fullCechH0Data,twoTermCochainH0Data,ModuleCat.comp_apply,
      ModuleCat.ExtendScalars.map_tmul,HomologicalComplex.extendMap_f,
      commonCechModelToFull,HomologicalComplex.comp_f,LinearMap.comp_apply,
      cartierCyclesToSmart,fullCechTruncationKernelEquiv]
    rfl
  commf' := by
    simp [cartierTranslatedH0Data,dualFiniteHR% cartierFiniteH0Data,
      ShortComplex.LeftHomologyData.map_f',HomologicalComplex.extend.leftHomologyData,
      fullCechH0Data,twoTermCochainH0Data]
  commπ := by
    simp [cartierTranslatedH0Data,dualFiniteHR% cartierFiniteH0Data,
      ShortComplex.LeftHomologyData.map_π,HomologicalComplex.extend.leftHomologyData_π,
      fullCechH0Data,twoTermCochainH0Data]

/-- The actual finite-model augmentation is sent to the original H0 map.
No alternative finite-model/cohomology isomorphism is substituted. -/
theorem originalCartierTranslatedArithmeticH0_model
    (L : C.X.Modules) (hL : LocallyRankOne L)
    (M : FiniteProjectiveModel R (commonCechTruncation C₀ L))
    (x : ((BC).obj (serreTranslatedFiniteModel M c)).homology c) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    arithmeticPointH0 C₀ σ L hL
      (originalCartierTranslatedArithmeticH0 C σ L
        (homologyMap ((BC).map (HomologicalComplex.extendMap
          (commonCechModelToFull C₀ L M) e)) c x)) =
      originalCartierFinitePointH0 C₀ L hL M σ c x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg (fun f => f x) (cartierTranslatedModelH0MapData C σ L M).homologyMap_comm
  simp only [ModuleCat.comp_apply] at h
  unfold originalCartierTranslatedArithmeticH0 originalCartierFinitePointH0
  simp only [LinearEquiv.trans_apply]
  rw [h]
  apply congrArg (arithmeticPointH0 C₀ σ L hL)
  generalize (dualFiniteHR% cartierFiniteH0Data σ M c).homologyIso.hom x = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy
  | tmul z x =>
      simp only [cartierTranslatedModelH0MapData,ModuleCat.ExtendScalars.map_tmul,
        LinearEquiv.baseChange_tmul,LinearMap.comp_apply,LinearEquiv.apply_symm_apply,
        originalCartierDirectFiniteH0,actualCanonicalModelH0,LinearEquiv.trans_apply]
      rfl
end ArithCoh.Faltings.RiemannRochConstruction
