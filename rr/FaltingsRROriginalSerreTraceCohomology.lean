import FaltingsRROriginalComplexDualEvaluation
import FaltingsRRActualArithmeticPointDeterminant04
import RequestProject.SerreLambda.ArithmeticSerreCanonical
import RequestProject.SerreLambda.IntegralDualDeterminantCoherence

/-! SOURCE ONLY / UNCOMPILED. The actual S3B trace and its chosen inverse
on the original complex H0 and FULL H1 carriers. Pairings are evaluation of
the original negative-transpose trace, not independently selected perfect
forms. The inverse is identified by its actual supplied chain homotopy. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.ComplexComparison
open scoped Classical TensorProduct
local macro "serreScalarHomotopy%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualConeScalarExtension
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C L hL
local notation "hS" => arithmeticSerreTarget_locallyRankOne C L hL
local notation "M" => commonCechFiniteModel C₀ L hL
local notation "N" => arithmeticSerreTargetFiniteModel C L hL
local notation "dD" => complexDifferential (K := K) (DRR.dualD (M).d)
local notation "dS" => complexDifferential (K := K) (N).d
local notation "T" => arithmeticS3BSerreTwoTermComparison C L hL
local notation "U" => arithmeticS3BSerreTwoTermInverse C L hL
local notation "eL₀" => originalRRFiniteModelPointH0 C₀ L hL M σ
local notation "eL₁" => originalRRFiniteModelPointH1 C₀ L hL M σ
local notation "eS₀" => originalRRFiniteModelPointH0 C₀ S hS N σ
local notation "eS₁" => originalRRFiniteModelPointH1 C₀ S hS N σ
local notation "H[" F "," q "]" => HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ F) q

/-- Literal twice scalar-extended S3B trace; no coordinate normalization. -/
def originalS3BComplexTrace :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermHom dS dD :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  originalComplexConeHom (K := K) T
/-- Literal twice scalar-extended inverse ALREADY used by SERRE_lambda. -/
def originalS3BComplexInverse :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermHom dD dS :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  originalComplexConeHom (K := K) U

theorem originalS3BComplexTrace_isQuasiIso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsQuasiIso (originalS3BComplexTrace C L hL σ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalComplexConeHom_isQuasiIso T (arithmeticS3BSerreTwoTermComparison_isQuasiIso C L hL)
theorem originalS3BComplexInverse_isQuasiIso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    IsQuasiIso (originalS3BComplexInverse C L hL σ) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  originalComplexConeHom_isQuasiIso U (arithmeticS3BSerreTwoTermInverse_isQuasiIso C L hL)

/-- The SAME original inverse equation survives both scalar extensions. -/
def originalS3BComplexInverse_trace_homotopy :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermHomotopy
      ((originalS3BComplexTrace C L hL σ).comp (originalS3BComplexInverse C L hL σ))
      (TwoTermHom.id dD) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let H := arithmeticS3BSerreTwoTermInverse_homotopy C L hL
  have HK := (serreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := K) H
  have HC := (serreScalarHomotopy% originalConeScalarExtensionHomotopy) (F := ℂ) HK
  simpa only [originalS3BComplexTrace, originalS3BComplexInverse, originalComplexConeHom,
    originalConeScalarExtensionHom, TwoTermHom.comp, TwoTermHom.id,
    LinearMap.baseChange_comp, LinearMap.baseChange_id] using HC

/-- The inverse map on actual kernels is the inverse of the actual trace. -/
theorem originalS3BComplexInverse_H0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H0map
      (originalS3BComplexInverse_isQuasiIso C L hL σ).1 =
    (LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H0map
      (originalS3BComplexTrace_isQuasiIso C L hL σ).1).symm := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.ext
  intro x
  apply (LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H0map
    (originalS3BComplexTrace_isQuasiIso C L hL σ).1).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := H0map_eq_of_homotopy (originalS3BComplexInverse_trace_homotopy C L hL σ)
  rw [TwoTermHom.H0map_comp, TwoTermHom.H0map_id] at h
  exact LinearMap.congr_fun h x

/-- The inverse map on the FULL quotient is the inverse of the actual trace. -/
theorem originalS3BComplexInverse_H1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H1map
      (originalS3BComplexInverse_isQuasiIso C L hL σ).2 =
    (LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H1map
      (originalS3BComplexTrace_isQuasiIso C L hL σ).2).symm := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.ext
  intro x
  apply (LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H1map
    (originalS3BComplexTrace_isQuasiIso C L hL σ).2).injective
  rw [LinearEquiv.apply_symm_apply]
  have h := H1map_eq_of_homotopy (originalS3BComplexInverse_trace_homotopy C L hL σ)
  rw [TwoTermHom.H1map_comp, TwoTermHom.H1map_id] at h
  exact LinearMap.congr_fun h x

/-- Original S6 pairing H1(SL) -> dual H0(L), retaining the exact original
finite augmentations and the negative-transpose evaluation. -/
def originalPointSerrePairing0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H[S,1] ≃ₗ[ℂ] Module.Dual ℂ H[L,0] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (eS₁).symm.trans
    ((LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H1map
      (originalS3BComplexTrace_isQuasiIso C L hL σ).2).trans
      ((originalComplexDualH1 σ (M).d).trans (eL₀).symm.dualMap))

/-- Original S6 pairing H0(SL) -> dual FULL H1(L). -/
def originalPointSerrePairing1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    H[S,0] ≃ₗ[ℂ] Module.Dual ℂ H[L,1] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (eS₀).symm.trans
    ((LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H0map
      (originalS3BComplexTrace_isQuasiIso C L hL σ).1).trans
      ((originalComplexDualH0 σ (M).d).trans (eL₁).symm.dualMap))

/-- Actual inverse-trace readback in degree zero. -/
theorem originalPointSerrePairing1_inverse (v : Module.Dual ℂ H[L,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointSerrePairing1 C L hL σ).symm v =
    eS₀ ((originalS3BComplexInverse C L hL σ).H0map
      ((originalComplexDualH0 σ (M).d).symm ((eL₁).dualMap v))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointSerrePairing1]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.dualMap_symm]
  rw [← originalS3BComplexInverse_H0 C L hL σ]
  rfl

/-- Actual inverse-trace readback in degree one, before any norm. -/
theorem originalPointSerrePairing0_inverse (v : Module.Dual ℂ H[L,0]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalPointSerrePairing0 C L hL σ).symm v =
    eS₁ ((originalS3BComplexInverse C L hL σ).H1map
      ((originalComplexDualH1 σ (M).d).symm ((eL₀).dualMap v))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointSerrePairing0]
  simp only [LinearEquiv.symm_trans_apply, LinearEquiv.dualMap_symm]
  rw [← originalS3BComplexInverse_H1 C L hL σ]
  rfl

/-- The literal official integral map transported to original pointLambda.
This definition supplies no scalar or metric comparison. -/
def originalPointSerreLambda :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLambda C₀ σ (complexLine C₀ σ L) ≃ₗ[ℂ]
      pointLambda C₀ σ (complexLine C₀ σ S) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalArithmeticPointLambdaEquiv C L hL σ).symm.trans
    (((SERRE_lambda C L hL).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C S hS σ))

end ArithCoh.Faltings.RiemannRochConstruction
