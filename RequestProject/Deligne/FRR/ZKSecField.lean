import RequestProject.Deligne.FRR.ZKPushout
import RequestProject.Deligne.FRR.ZChartSections
import Mathlib.RingTheory.Localization.BaseChange

/-! # Row Z15 `hdual` (R1'): sections of `X_K` over `ι⁻¹ V` inside `K(X)` (worker wF1)

`X` integral, `K` acting on `K(X)` by any `Algebra K K(X)` whose restriction to `𝓞 K` is the generic germ
of the constants (`hK`; FRR's `frrZConstAlgebraK` satisfies it by `IsFractionRing.lift_algebraMap` and
`frrZ_const_eq_germ`). For `V` an affine open containing the generic point:
* `frrZKGermAlg` (the generic germ `Γ(X, V) → K(X)` as an `𝓞 K`-algebra map), `frrZKTensorToF`
  (`K ⊗[𝓞 K] Γ(X, V) → K(X)`, `c ⊗ b ↦ c · germ b`), **`frrZKTensorToF_injective`** (localization at
  `𝓞 K ∖ 0`: `s • t = 1 ⊗ b`, germs of an integral scheme are injective), `frrZKTensorToF_range`;
* **`frrZKSecToF : Γ(X_K, ι⁻¹ V) →ₐ[K] K(X)`** (through `frrZKSectionAlgEquiv`),
  **`frrZKSecToF_injective`**, `frrZKSecToF_app` (`ι^♯ b ↦ germ b`), **`frrZKSecToF_range`**
  (the image is `K·germ(Γ(X, V))`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-! ### Sections of `X_K` inside `K(X)` -/

variable [IsIntegral C.X] [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))

/-- `𝓞 K` acting on `K(X)` through `K`. -/
abbrev frrZKFAlgebra : Algebra (𝓞 K) C.X.functionField :=
  ((algebraMap K C.X.functionField).comp (algebraMap (𝓞 K) K)).toAlgebra

theorem frrZKF_isScalarTower :
    letI := frrZKFAlgebra C
    IsScalarTower (𝓞 K) K C.X.functionField :=
  letI := frrZKFAlgebra C
  IsScalarTower.of_algebraMap_eq fun _ => rfl

include hK in
/-- The generic germ `Γ(X, V) → K(X)` is `𝓞 K`-linear. -/
def frrZKGermAlg (V : C.X.Opens) (hη : genericPoint C.X ∈ V) :
    letI := frrZKScalarAlgebra C V
    letI := frrZKFAlgebra C
    Γ(C.X, V) →ₐ[𝓞 K] C.X.functionField :=
  letI := frrZKScalarAlgebra C V
  letI := frrZKFAlgebra C
  { frrZGerm V hη with
    commutes' := fun r => by
      change frrZGerm V hη (resO le_top (baseHom C.f r)) = _
      rw [frrZGerm_res]
      exact (hK r).symm }

include hK in
/-- `K ⊗[𝓞 K] Γ(X, V) → K(X)`, `c ⊗ b ↦ c · germ b`. -/
def frrZKTensorToF (V : C.X.Opens) (hη : genericPoint C.X ∈ V) :
    frrZKTensor C V →ₐ[K] C.X.functionField :=
  letI := frrZKScalarAlgebra C V
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  Algebra.TensorProduct.lift (Algebra.ofId K C.X.functionField) (frrZKGermAlg C hK V hη)
    fun _ _ => Commute.all _ _

theorem frrZKTensorToF_tmul (V : C.X.Opens) (hη : genericPoint C.X ∈ V) (c : K) (b : Γ(C.X, V)) :
    letI := frrZKScalarAlgebra C V
    frrZKTensorToF C hK V hη (c ⊗ₜ[𝓞 K] b) = algebraMap K C.X.functionField c * frrZGerm V hη b := by
  letI := frrZKScalarAlgebra C V
  letI := frrZKFAlgebra C
  haveI := frrZKF_isScalarTower C
  exact Algebra.TensorProduct.lift_tmul _ _ _ c b

theorem frrZKTensorToF_injective (V : C.X.Opens) (hη : genericPoint C.X ∈ V) :
    Function.Injective (frrZKTensorToF C hK V hη) := by
  letI := frrZKScalarAlgebra C V
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨⟨b, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors (𝓞 K))
    (TensorProduct.mk (𝓞 K) K Γ(C.X, V) 1) t
  simp only [TensorProduct.mk_apply, Submonoid.smul_def] at hs
  have hs0 : (algebraMap (𝓞 K) K (s : 𝓞 K)) ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)
  have h1 : frrZKTensorToF C hK V hη ((s : 𝓞 K) • t) = 0 := by
    rw [← algebraMap_smul K, map_smul, ht, smul_zero]
  rw [hs, frrZKTensorToF_tmul, map_one, one_mul, ← map_zero (frrZGerm V hη)] at h1
  have hb := frrZGerm_injective V hη h1
  rw [hb, TensorProduct.tmul_zero, ← algebraMap_smul K] at hs
  exact (smul_eq_zero.mp hs).resolve_left hs0


theorem frrZKTensorToF_range (V : C.X.Opens) (hη : genericPoint C.X ∈ V) :
    Subalgebra.toSubmodule (frrZKTensorToF C hK V hη).range =
      Submodule.span K (Set.range (frrZGerm V hη)) := by
  letI := frrZKScalarAlgebra C V
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul c b =>
      change frrZKTensorToF C hK V hη (c ⊗ₜ[𝓞 K] b) ∈ _
      rw [frrZKTensorToF_tmul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨b, rfl⟩)
    | add t t' ht ht' => rw [map_add]; exact Submodule.add_mem _ ht ht'
  · rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine ⟨(1 : K) ⊗ₜ[𝓞 K] b, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frrZKTensorToF_tmul, map_one, one_mul]

/-- **Sections of `X_K` over `ι⁻¹ V` inside `K(X)`**: `Γ(X_K, ι⁻¹ V) →ₐ[K] K(X)`, injective with image
`K·germ(Γ(X, V))`. -/
def frrZKSecToF (V : C.X.Opens) (hV : IsAffineOpen V) (hη : genericPoint C.X ∈ V) :
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) →ₐ[K] C.X.functionField :=
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  (frrZKTensorToF C hK V hη).comp (frrZKSectionAlgEquiv C V hV).symm.toAlgHom

theorem frrZKSecToF_injective (V : C.X.Opens) (hV : IsAffineOpen V) (hη : genericPoint C.X ∈ V) :
    Function.Injective (frrZKSecToF C hK V hV hη) :=
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  (frrZKTensorToF_injective C hK V hη).comp (frrZKSectionAlgEquiv C V hV).symm.injective

theorem frrZKSecToF_app (V : C.X.Opens) (hV : IsAffineOpen V) (hη : genericPoint C.X ∈ V)
    (b : Γ(C.X, V)) : frrZKSecToF C hK V hV hη ((genericFibreι C).app V b) = frrZGerm V hη b := by
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  letI := frrZKScalarAlgebra C V
  have h : (frrZKSectionAlgEquiv C V hV).symm ((genericFibreι C).app V b) = (1 : K) ⊗ₜ[𝓞 K] b := by
    rw [AlgEquiv.symm_apply_eq]
    exact (frrZKSectionRingEquiv_includeRight C V hV b).symm
  change frrZKTensorToF C hK V hη ((frrZKSectionAlgEquiv C V hV).symm _) = _
  rw [h, frrZKTensorToF_tmul, map_one, one_mul]

theorem frrZKSecToF_range (V : C.X.Opens) (hV : IsAffineOpen V) (hη : genericPoint C.X ∈ V) :
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    Subalgebra.toSubmodule (frrZKSecToF C hK V hV hη).range =
      Submodule.span K (Set.range (frrZGerm V hη)) := by
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  rw [← frrZKTensorToF_range C hK V hη]
  congr 1
  ext f
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨frrZKSectionAlgEquiv C V hV t, by
      change frrZKTensorToF C hK V hη ((frrZKSectionAlgEquiv C V hV).symm _) = _
      rw [AlgEquiv.symm_apply_apply]; rfl⟩

end ArithCoh.Deligne.FRR
