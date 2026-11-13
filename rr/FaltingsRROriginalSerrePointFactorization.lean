import FaltingsRROriginalSerreTraceCohomology
import FaltingsRROriginalIntegralDualExterior
import FaltingsRRActualArithmeticPointDeterminant04
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! SOURCE ONLY / UNCOMPILED.

Factor the literal official original-point SERRE_lambda through its actual
finite-model ordinary reversal and the actual original S3B inverse. The
auxiliary coordinate cores are EXACTLY those of the fixed point-lambda
owner; the dual terms use its same construction with p1.dual and p0.dual.
No pairing, scalar, norm, or cohomology compatibility is a premise.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion

local macro "serrePointOwner%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointDeterminant04
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C L hL
local notation "hS" => arithmeticSerreTarget_locallyRankOne C L hL
local notation "M" => commonCechFiniteModel C₀ L hL
local notation "N" => arithmeticSerreTargetFiniteModel C L hL
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
local notation "q₀" => integralDeterminantData (𝓞 K) K (N).P0
local notation "q₁" => integralDeterminantData (𝓞 K) K (N).P1
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
local notation "D₀" => complexTerm (R := 𝓞 K) (K := K) (Module.Dual (𝓞 K) (M).P1)
local notation "D₁" => complexTerm (R := 𝓞 K) (K := K) (Module.Dual (𝓞 K) (M).P0)
local notation "W₀" => complexTerm (R := 𝓞 K) (K := K) (N).P0
local notation "W₁" => complexTerm (R := 𝓞 K) (K := K) (N).P1
local notation "dM" => complexDifferential (K := K) (M).d
local notation "dD" => complexDifferential (K := K) (DRR.dualD (M).d)
local notation "dN" => complexDifferential (K := K) (N).d
local notation "U" => arithmeticS3BSerreTwoTermInverse C L hL
local notation "eL₀" => originalRRFiniteModelPointH0 C₀ L hL M σ
local notation "eL₁" => originalRRFiniteModelPointH1 C₀ L hL M σ
local notation "eS₀" => originalRRFiniteModelPointH0 C₀ S hS N σ
local notation "eS₁" => originalRRFiniteModelPointH1 C₀ S hS N σ

-- These are the fixed owner's exact expressions, not newly chosen cores.
local instance : InnerProductSpace.Core ℂ V₀ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis p₀)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis p₁)
local instance : InnerProductSpace.Core ℂ D₀ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis (p₁).dual)
local instance : InnerProductSpace.Core ℂ D₁ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis (p₀).dual)
local instance : InnerProductSpace.Core ℂ W₀ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis q₀)
local instance : InnerProductSpace.Core ℂ W₁ :=
  (serrePointOwner% originalFiniteCoordinateCore) (complexTermBasis q₁)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup D₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup D₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup W₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup W₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ D₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ D₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ W₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ W₁ := InnerProductSpace.ofCore _

/-- The actual original finite-model reversal on H0/FULL-H1 determinant
lines, using the fixed owner's coordinate-core expressions above. -/
def originalSerreModelCohomologyDual :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    CohomologyLine (TwoTermH0 dM) (TwoTermH1 dM) ≃ₗ[ℂ]
      CohomologyLine (TwoTermH0 dD) (TwoTermH1 dD) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((cohomologyContraction dM).symm.trans (originalIntegralDualTop p₀ p₁ (M).d)).trans
    (cohomologyContraction dD)

/-- The integral reversal square, with the original full-cohomology
contractions appended and their inverse canceled literally. -/
theorem originalSerreModelCohomologyDual_square :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((integralDualDeterminant p₀ p₁ (M).d).baseChange (𝓞 K) ℂ _ _).trans
        (originalIntegralCohomologyCoordinate (p₁).dual (p₀).dual (DRR.dualD (M).d)) =
      (originalIntegralCohomologyCoordinate p₀ p₁ (M).d).trans
        (originalSerreModelCohomologyDual C L hL σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.ext
  intro x
  have h := LinearEquiv.congr_fun (originalIntegralDual_exterior_square p₀ p₁ (M).d) x
  simp only [LinearEquiv.trans_apply] at h
  simp only [originalIntegralCohomologyCoordinate, originalSerreModelCohomologyDual,
    originalIntegralDualTop, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [h]

/-- Unfolding the ACTUAL official map gives the original reversal followed
by the original inverse trace, whose full-cohomology action is the already
proved originalTwoTermTransport_topCohomology square. -/
theorem originalSerre_integralCohomology_square :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((SERRE_lambda C L hL).baseChange (𝓞 K) ℂ _ _).trans
        (originalIntegralCohomologyCoordinate q₀ q₁ (N).d) =
      (originalIntegralCohomologyCoordinate p₀ p₁ (M).d).trans
        ((originalSerreModelCohomologyDual C L hL σ).trans
          (cohomologyExteriorTransport
            (LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H0map
              (originalS3BComplexInverse_isQuasiIso C L hL σ).1)
            (LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H1map
              (originalS3BComplexInverse_isQuasiIso C L hL σ).2))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [SERRE_lambda, SERRE_lambda_chosen, arithmeticSerreLambdaChosenModels,
    LinearEquiv.baseChange_trans, LinearEquiv.trans_assoc,
    originalTwoTermTransport_topCohomology]
  rw [← LinearEquiv.trans_assoc, originalSerreModelCohomologyDual_square,
    LinearEquiv.trans_assoc]

/-- Exact factorization of the literal originalPointSerreLambda. Its first
and last arrows are the actual finite-model/HR augmentations, and its last
model arrows are precisely the H0 and FULL-H1 maps of the inverse already
used inside SERRE_lambda. No pairing or norm premise occurs. -/
theorem originalPointSerreLambda_factorization :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointSerreLambda C L hL σ =
      (cohomologyExteriorTransport (eL₀).symm (eL₁).symm).trans
        ((originalSerreModelCohomologyDual C L hL σ).trans
          (cohomologyExteriorTransport
            ((LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H0map
              (originalS3BComplexInverse_isQuasiIso C L hL σ).1).trans eS₀)
            ((LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H1map
              (originalS3BComplexInverse_isQuasiIso C L hL σ).2).trans eS₁))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let u0 := LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H0map
    (originalS3BComplexInverse_isQuasiIso C L hL σ).1
  let u1 := LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H1map
    (originalS3BComplexInverse_isQuasiIso C L hL σ).2
  have hLcomp : (cohomologyExteriorTransport eL₀ eL₁).trans
      (cohomologyExteriorTransport (eL₀).symm (eL₁).symm) =
      LinearEquiv.refl ℂ (CohomologyLine (TwoTermH0 dM) (TwoTermH1 dM)) := by
    have h := (serrePointOwner% originalCohomologyTransport_conjugate)
      (Module.finBasis ℂ (TwoTermH0 dM)) (Module.finBasis ℂ (TwoTermH1 dM))
      eL₀ eL₁ (LinearEquiv.refl ℂ (TwoTermH0 dM))
      (LinearEquiv.refl ℂ (TwoTermH1 dM))
      (LinearEquiv.refl ℂ (TwoTermH0 dM)) (LinearEquiv.refl ℂ (TwoTermH1 dM))
    simpa only [LinearEquiv.trans_refl, cohomologyExteriorTransport_refl,
      LinearEquiv.refl_trans] using h
  have hL : (cohomologyExteriorTransport eL₀ eL₁).symm =
      cohomologyExteriorTransport (eL₀).symm (eL₁).symm := by
    apply LinearEquiv.ext
    intro x
    have h := LinearEquiv.congr_fun hLcomp ((cohomologyExteriorTransport eL₀ eL₁).symm x)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.refl_apply] using h.symm
  have hS : (cohomologyExteriorTransport u0 u1).trans
      (cohomologyExteriorTransport eS₀ eS₁) =
      cohomologyExteriorTransport (u0.trans eS₀) (u1.trans eS₁) := by
    have h := (serrePointOwner% originalCohomologyTransport_conjugate)
      (Module.finBasis ℂ (TwoTermH0 dD)) (Module.finBasis ℂ (TwoTermH1 dD))
      (LinearEquiv.refl ℂ (TwoTermH0 dD)) (LinearEquiv.refl ℂ (TwoTermH1 dD))
      eS₀ eS₁ u0 u1
    simpa only [LinearEquiv.refl_symm, LinearEquiv.refl_trans,
      cohomologyExteriorTransport_refl] using h.symm
  apply LinearEquiv.ext
  intro x
  have hI := LinearEquiv.congr_fun (originalSerre_integralCohomology_square C L hL σ)
    ((originalIntegralCohomologyCoordinate p₀ p₁ (M).d).symm
      ((cohomologyExteriorTransport eL₀ eL₁).symm x))
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at hI
  simp only [originalPointSerreLambda,
    originalArithmeticPointLambdaEquiv_cohomologyCoordinate,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [hI, hL]
  exact LinearEquiv.congr_fun hS _

end ArithCoh.Faltings.RiemannRochConstruction
