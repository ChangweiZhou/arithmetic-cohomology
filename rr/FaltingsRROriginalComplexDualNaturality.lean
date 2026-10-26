import FaltingsRROriginalComplexDualEvaluation
import FaltingsRRActualIntegralConeExterior
import RequestProject.SerreLambda.IntegralDualNaturality

/-! SOURCE ONLY / UNCOMPILED. Evaluation readback for the original twice
scalar-extended contravariant dualHom. This is the local receiver for the
actual ideal-to-unit arrow in the point Serre pairing. No quasi-isomorphism,
extra chain square, scalar, metric, or determinant premise is supplied.
Both degree-one spaces remain the literal full cokernels. -/
noncomputable section
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.DRR.ComplexComparison

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
private theorem originalComplexDualTerm_dualMap_evaluation
    {P Q : Type*}
    [AddCommGroup P] [Module (𝓞 K) P]
    [AddCommGroup Q] [Module (𝓞 K) Q]
    [Module.Finite (𝓞 K) P] [Module.Projective (𝓞 K) P]
    [Module.Finite (𝓞 K) Q] [Module.Projective (𝓞 K) Q]
    (g : P →ₗ[𝓞 K] Q) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (φ : ℂ ⊗[K] (K ⊗[𝓞 K] Module.Dual (𝓞 K) Q)) (x : ℂ ⊗[K] (K ⊗[𝓞 K] P)),
    originalComplexDualTerm σ P ((g.dualMap.baseChange K).baseChange ℂ φ) x =
      originalComplexDualTerm σ Q φ ((g.baseChange K).baseChange ℂ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro φ x
  induction φ using TensorProduct.induction_on with
  | zero => simp
  | add φ ψ hφ hψ =>
      simp only [map_add, LinearMap.add_apply, hφ, hψ]
  | tmul z φ =>
      induction φ using TensorProduct.induction_on with
      | zero => simp
      | add φ ψ hφ hψ =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, hφ, hψ]
      | tmul a φ =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, hx, hy]
          | tmul w x =>
              induction x using TensorProduct.induction_on with
              | zero => simp
              | add x y hx hy =>
                  simp only [TensorProduct.tmul_add, map_add, hx, hy]
              | tmul b x =>
                  simp only [LinearMap.baseChange_tmul,
                    originalComplexDualTerm_evaluation, LinearMap.dualMap_apply]

section Cohomology
variable {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module (𝓞 K) P0]
  [AddCommGroup P1] [Module (𝓞 K) P1]
  [AddCommGroup Q0] [Module (𝓞 K) Q0]
  [AddCommGroup Q1] [Module (𝓞 K) Q1]
  [Module.Finite (𝓞 K) P0] [Module.Projective (𝓞 K) P0]
  [Module.Finite (𝓞 K) P1] [Module.Projective (𝓞 K) P1]
  [Module.Finite (𝓞 K) Q0] [Module.Projective (𝓞 K) Q0]
  [Module.Finite (𝓞 K) Q1] [Module.Projective (𝓞 K) Q1]
  {dP : P0 →ₗ[𝓞 K] P1} {dQ : Q0 →ₗ[𝓞 K] Q1}
  (f : TwoTermHom dP dQ)

/-- Pullback of a full dual-H1 class evaluates on the actual forward H0
map. The maps are the literal double scalar extensions of f and dualHom f. -/
theorem originalComplexDualH1_dualHom_evaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (y : TwoTermH1 (complexDifferential (K := K) (DRR.dualD dQ))) (x : TwoTermH0 (complexDifferential (K := K) dP)),
    originalComplexDualH1 σ dP
        ((originalComplexConeHom (K := K) (dualHom f)).H1map y) x =
      originalComplexDualH1 σ dQ y
        ((originalComplexConeHom (K := K) f).H0map x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro y x
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [TwoTermHom.H1map_mk, originalComplexDualH1_evaluation,
    originalComplexDualH1_evaluation, TwoTermHom.H0map_coe]
  change originalComplexDualTerm σ P0
      ((f.f0.dualMap.baseChange K).baseChange ℂ φ) x.val =
    originalComplexDualTerm σ Q0 φ ((f.f0.baseChange K).baseChange ℂ x.val)
  exact originalComplexDualTerm_dualMap_evaluation σ f.f0 φ x.val

/-- Pullback of a dual-H0 cocycle evaluates on the actual forward full-H1
map, with no new sign beyond the already fixed negative-transpose differential. -/
theorem originalComplexDualH0_dualHom_evaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ (y : TwoTermH0 (complexDifferential (K := K) (DRR.dualD dQ))) (x : TwoTermH1 (complexDifferential (K := K) dP)),
    originalComplexDualH0 σ dP
        ((originalComplexConeHom (K := K) (dualHom f)).H0map y) x =
      originalComplexDualH0 σ dQ y
        ((originalComplexConeHom (K := K) f).H1map x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro y x
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [TwoTermHom.H1map_mk, originalComplexDualH0_evaluation,
    originalComplexDualH0_evaluation, TwoTermHom.H0map_coe]
  change originalComplexDualTerm σ P1
      ((f.f1.dualMap.baseChange K).baseChange ℂ y.val) v =
    originalComplexDualTerm σ Q1 y.val ((f.f1.baseChange K).baseChange ℂ v)
  exact originalComplexDualTerm_dualMap_evaluation σ f.f1 y.val v

end Cohomology
end ArithCoh.Faltings.RiemannRochConstruction
