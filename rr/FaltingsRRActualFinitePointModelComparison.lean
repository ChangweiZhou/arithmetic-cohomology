import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualIntegralPointCohomology

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. The actual comparison of two finite
models over the SAME original common Cech truncation induces the identity on
original geometric HR. This is the independent-middle receiver in arithmetic
insertion, not a supplied cohomology or determinant comparison. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

private theorem originalModelH0_comparison (x : TwoTermH0 M.d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualCanonicalModelH0 C N ((projectiveModel_comparison M N).H0map x) =
      actualCanonicalModelH0 C M x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hx := LinearMap.congr_fun
    (H0map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  exact congrArg (commonCechTruncationH0 C L) hx

private theorem originalModelH1_comparison (x : TwoTermH1 M.d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    actualCanonicalModelH1 C hL N ((projectiveModel_comparison M N).H1map x) =
      actualCanonicalModelH1 C hL M x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hx := LinearMap.congr_fun
    (H1map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  exact congrArg (commonCechTruncationH1 C L hL) hx

/-- Same original H0 map after the actual double scalar extension. -/
theorem originalRRFiniteModelPointH0_comparison
    (x : TwoTermH0 (complexDifferential (K := K) M.d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalRRFiniteModelPointH0 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H0map x) =
    originalRRFiniteModelPointH0 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨x,rfl⟩ := (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)).surjective x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z y =>
    obtain ⟨y,rfl⟩ := (originalFiniteH0BaseChange (F := K) M.d).surjective y
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a t =>
      change originalRRFiniteModelPointH0 C L hL N σ
        ((originalConeScalarExtensionHom (F := ℂ)
          (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N))).H0map
          (originalFiniteH0BaseChange (M.d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t)))) = _
      rw [originalFiniteH0BaseChange_naturality, LinearMap.baseChange_tmul,
        originalFiniteH0BaseChange_naturality, LinearMap.baseChange_tmul,
        originalRRFiniteModelPointH0_tmul, originalRRFiniteModelPointH0_tmul,
        originalModelH0_comparison]

/-- Same original FULL H1 map. The model's integral torsion was not removed. -/
theorem originalRRFiniteModelPointH1_comparison
    (x : TwoTermH1 (complexDifferential (K := K) M.d)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalRRFiniteModelPointH1 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H1map x) =
    originalRRFiniteModelPointH1 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero,map_zero]
    | add x y hx hy => simp only [Submodule.Quotient.mk_add,map_add,hx,hy]
    | tmul z y =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero,Submodule.Quotient.mk_zero,map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add,Submodule.Quotient.mk_add,map_add,hx,hy]
      | tmul a t =>
        simp only [TwoTermHom.H1map_mk, originalComplexConeHom,
          originalConeScalarExtensionHom, LinearMap.baseChange_tmul,
          originalRRFiniteModelPointH1_mk_tmul]
        rw [← TwoTermHom.H1map_mk, originalModelH1_comparison]

end ArithCoh.Faltings.RiemannRochConstruction
