import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualIntegralPointCohomology

/-! PRIVATE UNCOMPILED SOURCE ASSEMBLY. The actual comparison of two finite
models over the SAME original common Cech truncation induces the identity on
original geometric HR. This is the independent-middle receiver in arithmetic
insertion, not a supplied cohomology or determinant comparison. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh.Archimedean ArithCoh.DRR.ComplexComparison
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

private theorem originalModelH0_comparison (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C N ((projectiveModel_comparison M N).H0map x) =
      actualCanonicalModelH0 C M x := by
  have hx := LinearMap.congr_fun
    (H0map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  exact congrArg (commonCechTruncationH0 C L) hx

private theorem originalModelH1_comparison (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL N ((projectiveModel_comparison M N).H1map x) =
      actualCanonicalModelH1 C hL M x := by
  have hx := LinearMap.congr_fun
    (H1map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  rw [TwoTermHom.H1map_comp, LinearMap.comp_apply] at hx
  simp only [actualCanonicalModelH1, LinearEquiv.trans_apply,
    LinearEquiv.ofBijective_apply]
  rw [hx]

/-- Same original H0 map after the actual double scalar extension. -/
theorem originalRRFiniteModelPointH0_comparison
    :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (x : TwoTermH0 (complexDifferential (K := K) M.d)),
    originalRRFiniteModelPointH0 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H0map x) =
    originalRRFiniteModelPointH0 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  obtain ⟨x,rfl⟩ := (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)).surjective x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z y =>
    revert y
    refine (originalFiniteH0BaseChange (F := K) M.d).surjective.forall.mpr ?_
    intro y
    beta_reduce
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
    | tmul a t =>
      change originalRRFiniteModelPointH0 C L hL N σ
        ((originalConeScalarExtensionHom (F := ℂ)
          (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N))).H0map
          (originalFiniteH0BaseChange (M.d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t)))) = _
      have h2 : (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N)).H0map
          (originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t)) =
          originalFiniteH0BaseChange (N).d
            (a ⊗ₜ[𝓞 K] (projectiveModel_comparison M N).H0map t) :=
        (originalFiniteH0BaseChange_naturality (F := K) _ _).trans
          (congrArg _ (LinearMap.baseChange_tmul _ _ _))
      have h1 : (originalConeScalarExtensionHom (F := ℂ)
          (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N))).H0map
          (originalFiniteH0BaseChange (M.d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t))) =
          originalFiniteH0BaseChange ((N).d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange (N).d
              (a ⊗ₜ[𝓞 K] (projectiveModel_comparison M N).H0map t)) :=
        (originalFiniteH0BaseChange_naturality (F := ℂ) _ _).trans
          (congrArg _ ((LinearMap.baseChange_tmul _ _ _).trans
            (congrArg (fun y => z ⊗ₜ[K] y) h2)))
      calc _ = originalRRFiniteModelPointH0 C L hL N σ
            (originalFiniteH0BaseChange ((N).d.baseChange K)
              (z ⊗ₜ[K] originalFiniteH0BaseChange (N).d
                (a ⊗ₜ[𝓞 K] (projectiveModel_comparison M N).H0map t))) :=
            congrArg (fun y => originalRRFiniteModelPointH0 C L hL N σ y) h1
        _ = arithmeticPointH0 C σ L hL
            ((σ a * z) ⊗ₜ[𝓞 K] actualCanonicalModelH0 C N
              ((projectiveModel_comparison M N).H0map t)) :=
            originalRRFiniteModelPointH0_tmul C L hL N σ z a _
        _ = arithmeticPointH0 C σ L hL
            ((σ a * z) ⊗ₜ[𝓞 K] actualCanonicalModelH0 C M t) :=
            congrArg (fun w => arithmeticPointH0 C σ L hL ((σ a * z) ⊗ₜ[𝓞 K] w))
              (originalModelH0_comparison (C := C) (L := L) (M := M) (N := N) t)
        _ = _ := (originalRRFiniteModelPointH0_tmul C L hL M σ z a t).symm

/-- Same original FULL H1 map. The model's integral torsion was not removed. -/
theorem originalRRFiniteModelPointH1_comparison
    :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (x : TwoTermH1 (complexDifferential (K := K) M.d)),
    originalRRFiniteModelPointH1 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H1map x) =
    originalRRFiniteModelPointH1 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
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
