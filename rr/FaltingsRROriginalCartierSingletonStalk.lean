import FaltingsRROriginalCartierSingletonTotal
import FaltingsRROriginalPointStalkSectionsNaturality

/-! SOURCE ONLY, UNCOMPILED. The actual original singleton sections, extended
from the arithmetic base, map to the SAME original ambient-stalk sections.
The map is extension-of-scalars composition followed by its actual counit.
The singleton/standardOpen equality is retained. No Ext comparison, point
normalization, or supplied commutative square occurs in this receiver. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.SerreLambda ArithCoh.SheafCoh ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Faltings.RRPointOriginalApplication
open scoped Classical TensorProduct ChangeOfRings
local macro "singletonStalk36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
local notation "R" => 𝓞 K

/-- Same singleton sections and same scalar action, with only the equality
of the singleton intersection with its original standard open transported. -/
def originalCartierSingletonChartIso (a : Fin (C.dimension+1))
    (M : (space R C.dimension).Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierSingletonFunctor C a).obj M ≅
      (ModuleCat.restrictScalars (standardChartScalar R C.dimension a)).obj
        (ModuleCat.of Γ(space R C.dimension, standardOpen R C.dimension a)
          Γ(M,standardOpen R C.dimension a)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : ModuleCat.of R (RSec (baseAction (pnBase R C.dimension) M)
      (standardOpen R C.dimension a)) ≅
      (ModuleCat.restrictScalars (standardChartScalar R C.dimension a)).obj
        (ModuleCat.of Γ(space R C.dimension, standardOpen R C.dimension a)
          Γ(M,standardOpen R C.dimension a)) :=
    LinearEquiv.toModuleIso
      { toFun := fun s => s
        invFun := fun s => s
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  simpa [originalCartierSingletonFunctor, stdInter, stdOpen, standardOpen] using e

@[reassoc] theorem originalCartierSingletonChartIso_natural
    (a : Fin (C.dimension+1))
    {M M' : (space R C.dimension).Modules} (u : M ⟶ M') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalCartierSingletonFunctor C a).map u ≫
      (originalCartierSingletonChartIso C a M').hom =
    (originalCartierSingletonChartIso C a M).hom ≫
      (ModuleCat.restrictScalars (standardChartScalar R C.dimension a)).map
        (s3bAffineSectionMap (standardOpen R C.dimension a) u) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  ext s
  simp [originalCartierSingletonChartIso, originalCartierSingletonFunctor,
    stdInter, stdOpen, standardOpen, s3bAffineSectionMap,
    LinearEquiv.toModuleIso, ModuleCat.comp_apply]

variable (E : RelEffCartierDivisor C.f) [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
attribute [local instance] coordinateAlgebra
local instance : Algebra R ℂ := (σ.comp (algebraMap R K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
variable (k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
local notation "i₀" => (singletonStalk36% originalPointChart) C E σ k
local notation "U" => standardOpen R C.dimension i₀
local notation "B" => (singletonStalk36% originalPointAmbientStalk) C E σ k
local notation "α" => standardChartScalar R C.dimension i₀
local notation "θ" => (singletonStalk36% originalPointCombinedStalkScalar) C E σ k
local notation "ρ" => (θ).comp α
local notation "F" => originalCartierSingletonFunctor C i₀

/-- The actual scalar-extension counit, NOT an asserted isomorphism. -/
def originalCartierSingletonStalkSections
    (M : (space R C.dimension).Modules) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars ρ).obj ((F).obj M) ⟶
      (ModuleCat.extendScalars θ).obj (ModuleCat.of Γ(space R C.dimension,U) Γ(M,U)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (ModuleCat.extendScalars ρ).map (originalCartierSingletonChartIso C i₀ M).hom ≫
    (ModuleCat.extendScalarsComp α θ).hom.app _ ≫
      (ModuleCat.extendScalars θ).map
        ((ModuleCat.extendRestrictScalarsAdj α).counit.app
          (ModuleCat.of Γ(space R C.dimension,U) Γ(M,U)))

theorem originalCartierSingletonStalkSections_one_tmul
    (M : (space R C.dimension).Modules) (s : (F).obj M) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonStalkSections C E σ k M ((1 : B) ⊗ₜ[R,ρ] s) =
      (1 : B) ⊗ₜ[Γ(space R C.dimension,U),θ]
        ((originalCartierSingletonChartIso C i₀ M).hom s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierSingletonStalkSections, ModuleCat.comp_apply,
    ModuleCat.ExtendScalars.map_tmul, ModuleCat.extendScalarsComp_hom_app_one_tmul,
    ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul]

@[reassoc] theorem originalCartierSingletonStalkSections_natural
    {M M' : (space R C.dimension).Modules} (u : M ⟶ M') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars ρ).map ((F).map u) ≫
      originalCartierSingletonStalkSections C E σ k M' =
    originalCartierSingletonStalkSections C E σ k M ≫
      (ModuleCat.extendScalars θ).map (s3bAffineSectionMap U u) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.ExtendScalars.hom_ext
  intro s
  have h := congrArg (fun f => f s)
    (originalCartierSingletonChartIso_natural C i₀ u)
  simpa only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul,
    originalCartierSingletonStalkSections_one_tmul] using
      congrArg (fun t => (1 : B) ⊗ₜ[Γ(space R C.dimension,U),θ] t) h

/-- The same scalar sections followed by the existing Data36 geometric
comparison. All tensor factors are original; the target is genuine Γ(Spec B,
pullback(restrict M)), never a purported ambient-stalk-to-curve pullback. -/
def originalCartierSingletonStalkGeometricSections
    (M : (space R C.dimension).Modules)
    [(M.restrict ((singletonStalk36% originalPointArithmeticChartAffine)
      C E σ k).fromSpec).IsQuasicoherent] :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars ρ).obj ((F).obj M) ⟶
      (singletonStalk36% originalPointStalkGeometricSections) C E σ k M :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalCartierSingletonStalkSections C E σ k M ≫
    (ModuleCat.extendScalarsComp
      ((singletonStalk36% originalPointAffineScalar) C E σ k)
      ((singletonStalk36% originalPointStalkScalar) C E σ k)).hom.app _ ≫
    ((singletonStalk36% originalPointStalkGeometricSectionsIso) C E σ k M).hom

theorem originalCartierSingletonStalkGeometricSections_one_tmul
    (M : (space R C.dimension).Modules)
    [(M.restrict ((singletonStalk36% originalPointArithmeticChartAffine)
      C E σ k).fromSpec).IsQuasicoherent] (s : (F).obj M) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalCartierSingletonStalkGeometricSections C E σ k M ((1 : B) ⊗ₜ[R,ρ] s) =
      affinePullbackSectionsUnit (CommRingCat.ofHom θ)
        (M.restrict ((singletonStalk36% originalPointArithmeticChartAffine)
          C E σ k).fromSpec)
        ((affineOpenSectionsIso M U
          ((singletonStalk36% originalPointArithmeticChartAffine) C E σ k)).inv
          ((originalCartierSingletonChartIso C i₀ M).hom s)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalCartierSingletonStalkGeometricSections, ModuleCat.comp_apply,
    originalCartierSingletonStalkSections_one_tmul,
    ModuleCat.extendScalarsComp_hom_app_one_tmul,
    (singletonStalk36% originalPointStalkGeometricSectionsIso_one_tmul)]

@[reassoc] theorem originalCartierSingletonStalkGeometricSections_natural
    {M M' : (space R C.dimension).Modules}
    [(M.restrict ((singletonStalk36% originalPointArithmeticChartAffine)
      C E σ k).fromSpec).IsQuasicoherent]
    [(M'.restrict ((singletonStalk36% originalPointArithmeticChartAffine)
      C E σ k).fromSpec).IsQuasicoherent] (u : M ⟶ M') :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ModuleCat.extendScalars ρ).map ((F).map u) ≫
      originalCartierSingletonStalkGeometricSections C E σ k M' =
    originalCartierSingletonStalkGeometricSections C E σ k M ≫
      (singletonStalk36% originalPointStalkGeometricSectionMap) C E σ k u := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  unfold originalCartierSingletonStalkGeometricSections
  rw [originalCartierSingletonStalkSections_natural_assoc]
  have ht := (ModuleCat.extendScalarsComp
    ((singletonStalk36% originalPointAffineScalar) C E σ k)
    ((singletonStalk36% originalPointStalkScalar) C E σ k)).hom.naturality
      (s3bAffineSectionMap U u)
  simp only [Functor.comp_map] at ht
  rw [← Category.assoc, ht, Category.assoc,
    originalPointStalkGeometricSectionsIso_natural]
  simp only [Category.assoc]

end ArithCoh.Faltings.RiemannRochConstruction
