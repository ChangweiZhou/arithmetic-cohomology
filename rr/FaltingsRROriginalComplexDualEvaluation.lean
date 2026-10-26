import RequestProject.SerreLambda.IntegralDualDeterminant
import RequestProject.Arith.TwoTermQuasiIsoCore
import RequestProject.DRR.ComplexComparison.ExteriorComparison
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Data.Complex.Basic

/-! PRIVATE SOURCE ASSEMBLY / UNCOMPILED.

Evaluation-normalized ordinary duality for the actual twice scalar-extended
finite differential. The first dual base change is the accepted integral
finite-projective map, not an integral freeness assumption. The second is
Mathlib's finite-dimensional base-change map over K.

The cohomology maps use the literal kernel and FULL cokernel of the original
complex differential. In particular, integral H1 is never replaced by its
torsion-free quotient. No metric, norm, scalar choice, or complex splitting
is supplied. For the original endpoint specialize d to (commonCechFiniteModel
C L hL).d, or to the actual finite projective model M.d already in use.
-/
noncomputable section
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda
open ArithCoh.DRR.ComplexComparison

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
section Term
variable (P : Type*) [AddCommGroup P] [Module (𝓞 K) P]
  [Module.Finite (𝓞 K) P] [Module.Projective (𝓞 K) P]

/-- The actual ordinary integral dual, extended first to K and then to ℂ,
identified by evaluation with the dual of the original complex term. -/
def originalComplexDualTerm :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[𝓞 K] Module.Dual (𝓞 K) P)) ≃ₗ[ℂ]
      Module.Dual ℂ (ℂ ⊗[K] (K ⊗[𝓞 K] P)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((integralDualBaseChange (R := 𝓞 K) (K := K) P).baseChange K ℂ _ _).trans
    (TensorProduct.isBaseChange K (K ⊗[𝓞 K] P) ℂ).toDualBaseChange

/-- Evaluation on outer pure tensors, without assuming a generic functional
or vector is a pure tensor over the ring of integers. -/
@[simp] theorem originalComplexDualTerm_outer_evaluation
    (z w : ℂ) (φ : K ⊗[𝓞 K] Module.Dual (𝓞 K) P)
    (x : K ⊗[𝓞 K] P) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalComplexDualTerm σ P (z ⊗ₜ[K] φ) (w ⊗ₜ[K] x) =
      z * w * σ (integralDualBaseChange (R := 𝓞 K) (K := K) P φ x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalComplexDualTerm, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul]
  rw [TensorProduct.tmul_eq_smul_one_tmul w x, map_smul]
  have h : ((TensorProduct.isBaseChange K (K ⊗[𝓞 K] P) ℂ).toDualBaseChange
      (z ⊗ₜ[K] integralDualBaseChange (R := 𝓞 K) (K := K) P φ)) (1 ⊗ₜ[K] x) =
      z * algebraMap K ℂ (integralDualBaseChange (R := 𝓞 K) (K := K) P φ x) :=
    IsBaseChange.toDualBaseChange_tmul _ z _ x
  rw [h]
  change w * (z * σ (integralDualBaseChange (R := 𝓞 K) (K := K) P φ x)) = _
  ring

private theorem originalIntegralDualTerm_evaluation
    (a b : K) (φ : Module.Dual (𝓞 K) P) (x : P) :
    integralDualBaseChange (R := 𝓞 K) (K := K) P
      (a ⊗ₜ[𝓞 K] φ) (b ⊗ₜ[𝓞 K] x) =
      a * b * algebraMap (𝓞 K) K (φ x) := by
  rw [integralDualBaseChange_tmul, LinearMap.smul_apply,
    TensorProduct.tmul_eq_smul_one_tmul b x, map_smul,
    integralDualChart_apply]
  simp only [smul_eq_mul]
  ring

/-- Double pure tensors determine the precise evaluation normalization.
There is no unspecified scalar factor in this comparison. -/
@[simp] theorem originalComplexDualTerm_evaluation
    (z w : ℂ) (a b : K) (φ : Module.Dual (𝓞 K) P) (x : P) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalComplexDualTerm σ P (z ⊗ₜ[K] (a ⊗ₜ[𝓞 K] φ))
      (w ⊗ₜ[K] (b ⊗ₜ[𝓞 K] x)) =
      z * w * σ (a * b * algebraMap (𝓞 K) K (φ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalComplexDualTerm_outer_evaluation, originalIntegralDualTerm_evaluation]

variable {P} in
/-- The actual complex reference frame of the integral dual determinant
data maps to the literal dual basis of the original complex frame. -/
theorem originalComplexDualTerm_basis
    (p : IntegralDeterminantData (𝓞 K) K P) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (complexTermBasis p.dual).map (originalComplexDualTerm σ P) =
      (complexTermBasis p).dualBasis := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Module.Basis.eq_of_apply_eq
  intro i
  obtain ⟨i, rfl⟩ : ∃ i' : Fin p.rank, (i' : Fin p.dual.rank) = i := ⟨i, rfl⟩
  apply (complexTermBasis p).ext
  intro j
  rw [Module.Basis.map_apply]
  simp only [Module.Basis.dualBasis_apply]
  simp only [complexTermBasis, Module.Basis.baseChange_apply]
  change originalComplexDualTerm σ P
      (1 ⊗ₜ[K] integralDualBasis p.basis i) (1 ⊗ₜ[K] p.basis j) = _
  rw [originalComplexDualTerm_outer_evaluation, integralDualBasis_evaluation]
  by_cases h : i = j
  · subst h
    have hr : p.basis.repr (p.basis i) i = 1 := by
      rw [Module.Basis.repr_self, Finsupp.single_apply, if_pos rfl]
    rw [Module.Basis.baseChange_repr_tmul]
    erw [hr]
    simp
  · have hr : p.basis.repr (p.basis j) i = 0 := by
      rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg (Ne.symm h)]
    rw [Module.Basis.baseChange_repr_tmul]
    erw [hr]
    simp [h]

end Term

section Differential
variable {P0 P1 : Type*}
  [AddCommGroup P0] [Module (𝓞 K) P0]
  [AddCommGroup P1] [Module (𝓞 K) P1]
  [Module.Finite (𝓞 K) P0] [Module.Projective (𝓞 K) P0]
  [Module.Finite (𝓞 K) P1] [Module.Projective (𝓞 K) P1]
  (d : P0 →ₗ[𝓞 K] P1)

/-- Evaluation of the actual twice extended negative transpose. The minus
sign belongs to the original differential, not to a later determinant choice. -/
theorem originalComplexDualTerm_dualD_evaluation
    (φ :letI : Algebra K ℂ := σ.toAlgebra;  ℂ ⊗[K] (K ⊗[𝓞 K] Module.Dual (𝓞 K) P1))
    (x :letI : Algebra K ℂ := σ.toAlgebra;  ℂ ⊗[K] (K ⊗[𝓞 K] P0)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalComplexDualTerm σ P0 (((DRR.dualD d).baseChange K).baseChange ℂ φ) x =
      -(originalComplexDualTerm σ P1 φ ((d.baseChange K).baseChange ℂ x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction φ using TensorProduct.induction_on with
  | zero => simp
  | add φ ψ hφ hψ =>
      simp only [map_add, LinearMap.add_apply, hφ, hψ, neg_add]
  | tmul z φ =>
      induction φ using TensorProduct.induction_on with
      | zero => simp
      | add φ ψ hφ hψ =>
          simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply,
            hφ, hψ, neg_add]
      | tmul a φ =>
          induction x using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, hx, hy, neg_add]
          | tmul w x =>
              induction x using TensorProduct.induction_on with
              | zero => simp
              | add x y hx hy =>
                  simp only [TensorProduct.tmul_add, map_add, hx, hy, neg_add]
              | tmul b x =>
                  simp only [LinearMap.baseChange_tmul,
                    originalComplexDualTerm_evaluation, DRR.dualD_apply_apply,
                    map_neg, mul_neg]

/-- The actual scalar-extended ordinary dual complex and the negative
transpose of the actual complex fibre have this exact commuting square. -/
theorem originalComplexDualTerm_dualD :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (originalComplexDualTerm σ P0).toLinearMap.comp
        (((DRR.dualD d).baseChange K).baseChange ℂ) =
      (DRR.dualD ((d.baseChange K).baseChange ℂ)).comp
        (originalComplexDualTerm σ P1).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact originalComplexDualTerm_dualD_evaluation σ d φ x

private def originalComplexDualH0Annihilator :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 (((DRR.dualD d).baseChange K).baseChange ℂ) ≃ₗ[ℂ]
      (LinearMap.range ((d.baseChange K).baseChange ℂ)).dualAnnihilator :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  {
  toFun := fun φ => ⟨originalComplexDualTerm σ P1 φ.val, by
    rw [Submodule.mem_dualAnnihilator]
    rintro y ⟨x, rfl⟩
    have h := originalComplexDualTerm_dualD_evaluation σ d φ.val x
    rw [φ.property, map_zero, LinearMap.zero_apply] at h
    exact neg_eq_zero.mp h.symm⟩
  ,invFun := fun ψ => ⟨(originalComplexDualTerm σ P1).symm ψ.val, by
    apply (originalComplexDualTerm σ P0).injective
    rw [map_zero]
    apply LinearMap.ext
    intro x
    rw [originalComplexDualTerm_dualD_evaluation, LinearEquiv.apply_symm_apply]
    rw [(Submodule.mem_dualAnnihilator ψ.val).mp ψ.property _ ⟨x, rfl⟩,
      neg_zero, LinearMap.zero_apply]⟩
  ,left_inv := fun φ => by
    apply Subtype.ext
    exact (originalComplexDualTerm σ P1).symm_apply_apply φ.val
  ,right_inv := fun ψ => by
    apply Subtype.ext
    exact (originalComplexDualTerm σ P1).apply_symm_apply ψ.val
  ,map_add' := fun φ ψ => by
    apply Subtype.ext
    exact (originalComplexDualTerm σ P1).map_add φ.val ψ.val
  ,map_smul' := fun z φ => by
    apply Subtype.ext
    exact (originalComplexDualTerm σ P1).map_smul z φ.val }

/-- Dual-model H0 is dual FULL original H1, through literal quotient
evaluation. This is not a free-part replacement of integral H1. -/
def originalComplexDualH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 (((DRR.dualD d).baseChange K).baseChange ℂ) ≃ₗ[ℂ]
      Module.Dual ℂ (TwoTermH1 ((d.baseChange K).baseChange ℂ)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalComplexDualH0Annihilator σ d).trans
    (Submodule.dualQuotEquivDualAnnihilator
      (LinearMap.range ((d.baseChange K).baseChange ℂ))).symm

/-- H0 readback on an arbitrary representative of the FULL H1 quotient. -/
@[simp] theorem originalComplexDualH0_evaluation
    (φ :letI : Algebra K ℂ := σ.toAlgebra;  TwoTermH0 (((DRR.dualD d).baseChange K).baseChange ℂ))
    (x :letI : Algebra K ℂ := σ.toAlgebra;  ℂ ⊗[K] (K ⊗[𝓞 K] P1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalComplexDualH0 σ d φ (Submodule.Quotient.mk x) =
      originalComplexDualTerm σ P1 φ.val x :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

private def originalComplexDualH1Restriction :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[K] (K ⊗[𝓞 K] Module.Dual (𝓞 K) P0)) →ₗ[ℂ]
      Module.Dual ℂ (TwoTermH0 ((d.baseChange K).baseChange ℂ)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (LinearMap.ker ((d.baseChange K).baseChange ℂ)).dualRestrict.comp
    (originalComplexDualTerm σ P0).toLinearMap

private theorem originalComplexDualH1Restriction_surjective :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Function.Surjective (originalComplexDualH1Restriction σ d) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro ψ
  obtain ⟨φ, hφ⟩ :=
    (Subspace.dualRestrict_surjective
      (W := LinearMap.ker ((d.baseChange K).baseChange ℂ))) ψ
  refine ⟨(originalComplexDualTerm σ P0).symm φ, ?_⟩
  change (LinearMap.ker ((d.baseChange K).baseChange ℂ)).dualRestrict
      (originalComplexDualTerm σ P0 ((originalComplexDualTerm σ P0).symm φ)) = ψ
  rw [LinearEquiv.apply_symm_apply, hφ]

/-- The kernel is exactly the image of the ORIGINAL twice extended negative
transpose. The quotient is not replaced by a merely equidimensional space. -/
private theorem originalComplexDualH1Restriction_ker :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    LinearMap.ker (originalComplexDualH1Restriction σ d) =
      LinearMap.range (((DRR.dualD d).baseChange K).baseChange ℂ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  ext φ
  constructor
  · intro hφ
    have hφ' : originalComplexDualTerm σ P0 φ ∈
        (LinearMap.ker ((d.baseChange K).baseChange ℂ)).dualAnnihilator := hφ
    have hφ'' : originalComplexDualTerm σ P0 φ ∈
        LinearMap.range ((d.baseChange K).baseChange ℂ).dualMap := by
      simpa only [LinearMap.range_dualMap_eq_dualAnnihilator_ker] using hφ'
    obtain ⟨ψ, hψ⟩ := hφ''
    refine ⟨(originalComplexDualTerm σ P1).symm (-ψ), ?_⟩
    apply (originalComplexDualTerm σ P0).injective
    apply LinearMap.ext
    intro x
    rw [originalComplexDualTerm_dualD_evaluation, LinearEquiv.apply_symm_apply]
    change -(-(ψ (((d.baseChange K).baseChange ℂ) x))) =
      originalComplexDualTerm σ P0 φ x
    rw [neg_neg]
    exact LinearMap.congr_fun hψ x
  · rintro ⟨ψ, rfl⟩
    apply LinearMap.ext
    intro x
    change originalComplexDualTerm σ P0
      (((DRR.dualD d).baseChange K).baseChange ℂ ψ) x.val = 0
    rw [originalComplexDualTerm_dualD_evaluation, x.property, map_zero, neg_zero]

/-- Dual-model FULL H1 is dual original H0, by restriction on quotient
representatives. Over ℂ restriction is onto, and its kernel is the actual
negative-transpose image proved above. -/
def originalComplexDualH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 (((DRR.dualD d).baseChange K).baseChange ℂ) ≃ₗ[ℂ]
      Module.Dual ℂ (TwoTermH0 ((d.baseChange K).baseChange ℂ)) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (Submodule.quotEquivOfEq _ _ (originalComplexDualH1Restriction_ker σ d).symm).trans
    ((originalComplexDualH1Restriction σ d).quotKerEquivOfSurjective
      (originalComplexDualH1Restriction_surjective σ d))

/-- H1 readback on the literal dual quotient and an original H0 cocycle. -/
@[simp] theorem originalComplexDualH1_evaluation
    (φ :letI : Algebra K ℂ := σ.toAlgebra;  ℂ ⊗[K] (K ⊗[𝓞 K] Module.Dual (𝓞 K) P0))
    (x :letI : Algebra K ℂ := σ.toAlgebra;  TwoTermH0 ((d.baseChange K).baseChange ℂ)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalComplexDualH1 σ d (Submodule.Quotient.mk φ) x =
      originalComplexDualTerm σ P0 φ x.val :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

end Differential
end ArithCoh.Faltings.RiemannRochConstruction
