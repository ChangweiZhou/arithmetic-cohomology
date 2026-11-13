import FaltingsRRActualArithmeticPointDeterminant04
import FaltingsRRActualCompatibleDoubleBaseChange
import FaltingsRRActualHaarChiIsoTransport
import RequestProject.SerreLambda.ArithmeticSerreCanonical

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. Specialization of the existing
actual model and original point-cohomology naturality to the arithmetic
lambda map of a genuine sheaf isomorphism. No alternate determinant map,
metric isometry, rank or commuting-square premise is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.SheafCoh ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (u : L ≅ L') (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "M" => commonCechFiniteModel C₀ L hL
local notation "N" => commonCechFiniteModel C₀ L' hL'
local notation "f" => commonCechSourceModelMap C₀ u.hom M N
local notation "hf" => modelComparisonAlong_isQuasiIso M N
  (commonCechTruncationMap C₀ u.hom) (commonCechTruncationMap_isQuasiIso C₀ u)
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local notation "e₀" => originalRRFiniteModelPointH0 C₀ L hL M σ
local notation "e₁" => originalRRFiniteModelPointH1 C₀ L hL M σ
local notation "e'₀" => originalRRFiniteModelPointH0 C₀ L' hL' N σ
local notation "e'₁" => originalRRFiniteModelPointH1 C₀ L' hL' N σ

private theorem originalArithmeticIsoPointH0
    (x : TwoTermH0 (complexDifferential (K := K) (M).d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    e'₀ ((originalComplexConeHom (K := K) f).H0map x) =
      cohomologyLinearMap φ ((PB).map u.hom) 0 (e₀ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change arithmeticPointH0 C₀ σ L' hL'
    (((actualCanonicalModelH0 C₀ N).baseChange (𝓞 K) ℂ _ _)
      (originalDoubleFiniteH0 (K := K) (N).d
        ((originalComplexConeHom (K := K) f).H0map x))) = _
  rw [originalDoubleFiniteH0_naturality]
  change arithmeticPointH0 C₀ σ L' hL'
    (((actualCanonicalModelH0 C₀ N).baseChange (𝓞 K) ℂ _ _)
      (((f).H0map.baseChange ℂ) (originalDoubleFiniteH0 (K := K) (M).d x))) =
    cohomologyLinearMap φ ((PB).map u.hom) 0
      (arithmeticPointH0 C₀ σ L hL
        (((actualCanonicalModelH0 C₀ M).baseChange (𝓞 K) ℂ _ _)
          (originalDoubleFiniteH0 (K := K) (M).d x)))
  generalize originalDoubleFiniteH0 (K := K) (M).d x = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul z a =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      actualCanonicalModelH0_naturality, LinearEquiv.baseChange_tmul]
    exact LinearMap.congr_fun (actualIsoPointH0_naturality C₀ L L' hL hL' u.hom σ)
      (z ⊗ₜ[𝓞 K] actualCanonicalModelH0 C₀ M a)

private theorem originalArithmeticIsoPointH1
    (x : TwoTermH1 (complexDifferential (K := K) (M).d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    e'₁ ((originalComplexConeHom (K := K) f).H1map x) =
      cohomologyLinearMap φ ((PB).map u.hom) 1 (e₁ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change arithmeticPointH1 C₀ σ L' hL'
    (((actualCanonicalModelH1 C₀ hL' N).baseChange (𝓞 K) ℂ _ _)
      (originalDoubleFiniteH1 (K := K) (N).d
        ((originalComplexConeHom (K := K) f).H1map x))) = _
  rw [originalDoubleFiniteH1_naturality]
  change arithmeticPointH1 C₀ σ L' hL'
    (((actualCanonicalModelH1 C₀ hL' N).baseChange (𝓞 K) ℂ _ _)
      (((f).H1map.baseChange ℂ) (originalDoubleFiniteH1 (K := K) (M).d x))) =
    cohomologyLinearMap φ ((PB).map u.hom) 1
      (arithmeticPointH1 C₀ σ L hL
        (((actualCanonicalModelH1 C₀ hL M).baseChange (𝓞 K) ℂ _ _)
          (originalDoubleFiniteH1 (K := K) (M).d x)))
  generalize originalDoubleFiniteH1 (K := K) (M).d x = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul z a =>
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul,
      actualCanonicalModelH1_naturality, LinearEquiv.baseChange_tmul]
    exact LinearMap.congr_fun (actualIsoPointH1_naturality C₀ L L' hL hL' u.hom σ)
      (z ⊗ₜ[𝓞 K] actualCanonicalModelH1 C₀ hL M a)

private theorem originalArithmeticModelPointH0_iso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalArithmeticModelPointH0 C L hL σ L' hL' f hf =
      cohomologyEquiv φ ((PB).mapIso u) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (e₀).surjective x
  simp only [originalArithmeticModelPointH0, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply]
  exact originalArithmeticIsoPointH0 C hL hL' u σ y

private theorem originalArithmeticModelPointH1_iso :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalArithmeticModelPointH1 C L hL σ L' hL' f hf =
      cohomologyEquiv φ ((PB).mapIso u) 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (e₁).surjective x
  simp only [originalArithmeticModelPointH1, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.ofBijective_apply]
  exact originalArithmeticIsoPointH1 C hL hL' u σ y

/-- The actual integral arithmeticLambdaIsoMap on the fixed original
point-lambda carriers. The specializations used in adjunction are the
original scalar-kernel and evaluation-normalized dual-kernel isomorphisms. -/
theorem originalArithmeticLambdaIsoMap_point :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((arithmeticLambdaIsoMap C hL hL' u).baseChange (𝓞 K) ℂ _ _).trans
      (originalArithmeticPointLambdaEquiv C L' hL' σ) =
    (originalArithmeticPointLambdaEquiv C L hL σ).trans
      (determinantEquiv φ ((PB).mapIso u)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := originalArithmeticPointLambdaEquiv_modelTransport C L hL σ L' hL' f hf
  rw [originalArithmeticModelPointH0_iso, originalArithmeticModelPointH1_iso,
    cohomologyExteriorTransport_eq_determinantEquiv] at h
  exact h

end ArithCoh.Faltings.RiemannRochConstruction
