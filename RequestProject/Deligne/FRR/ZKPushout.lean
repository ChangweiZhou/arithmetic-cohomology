import RequestProject.Deligne.FRR.ZKTensor

/-! # Row Z15 `hdual` (R1'): `Γ(X_K, ι⁻¹ V) ≅ K ⊗[𝓞 K] Γ(X, V)` as `K`-algebras (worker wF1)

Continues `ZKTensor`. For `V` an affine open of the arithmetic surface `X`, `K` acting on `X_K` through
`Spec K` (A06's `baseSecHom (baseHom (genericFibreMap C))`, `frrZKBase`):
* **`frrZKSectionAlgEquiv : K ⊗[𝓞 K] Γ(X, V) ≃ₐ[K] Γ(X_K, ι⁻¹ V)`**, `frrZKSectionAlgEquiv_tmul`
  (`c ⊗ b ↦ c · ι^♯ b`);
* `frrZK_scalar_compat`, `frrZK_isScalarTower_arith/field`, and **`frrZK_isPushout`**:
  `Algebra.IsPushout (𝓞 K) K Γ(X, V) Γ(X_K, ι⁻¹ V)` (FRR's `complexFibreAffine_isPushout` with `K`
  for `ℂ`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
open TensorProduct

namespace ArithCoh.Deligne.FRR

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)


/-- **`K ⊗[𝓞 K] Γ(X, V) ≃ₐ[K] Γ(X_K, ι⁻¹ V)`** (`K` acting on `X_K` through `Spec K`). -/
def frrZKSectionAlgEquiv (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    frrZKTensor C V ≃ₐ[K] Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  letI := frrZKScalarAlgebra C V
  AlgEquiv.ofRingEquiv (f := frrZKSectionRingEquiv C V hV) fun c => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact frrZKSectionRingEquiv_includeLeft C V hV c

theorem frrZKSectionAlgEquiv_tmul (V : C.X.Opens) (hV : IsAffineOpen V) (c : K) (b : Γ(C.X, V)) :
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    letI := frrZKScalarAlgebra C V
    frrZKSectionAlgEquiv C V hV (c ⊗ₜ[𝓞 K] b) =
      frrZKBase C (genericFibreι C ⁻¹ᵁ V) c * (genericFibreι C).app V b := by
  letI := frrZKScalarAlgebra C V
  have h : c ⊗ₜ[𝓞 K] b = (c ⊗ₜ[𝓞 K] (1 : Γ(C.X, V))) * ((1 : K) ⊗ₜ[𝓞 K] b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  change frrZKSectionRingEquiv C V hV _ = _
  rw [h, map_mul, frrZKSectionRingEquiv_includeLeft, frrZKSectionRingEquiv_includeRight]

/-! ### The pushout structure -/

/-- `Γ(X, V)` acts on `Γ(X_K, ι⁻¹ V)` by pullback. -/
abbrev frrZKFibreAlgebra (V : C.X.Opens) :
    Algebra Γ(C.X, V) Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  ((genericFibreι C).app V).hom.toAlgebra

/-- `𝓞 K` acts on `Γ(X_K, ι⁻¹ V)` through `Γ(X, V)`. -/
abbrev frrZKArithAlgebra (V : C.X.Opens) : Algebra (𝓞 K) Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  (((genericFibreι C).app V).hom.comp (frrZKScalar C V)).toAlgebra

theorem frrZK_isScalarTower_arith (V : C.X.Opens) :
    letI := frrZKFibreAlgebra C V
    letI := frrZKArithAlgebra C V
    letI := frrZKScalarAlgebra C V
    IsScalarTower (𝓞 K) Γ(C.X, V) Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  letI := frrZKFibreAlgebra C V
  letI := frrZKArithAlgebra C V
  letI := frrZKScalarAlgebra C V
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem frrZK_scalar_compat (V : C.X.Opens) (hV : IsAffineOpen V) (a : 𝓞 K) :
    frrZKBase C (genericFibreι C ⁻¹ᵁ V) (algebraMap (𝓞 K) K a) =
      (genericFibreι C).app V (frrZKScalar C V a) := by
  letI := frrZKScalarAlgebra C V
  rw [← frrZKSectionRingEquiv_includeLeft C V hV, ← frrZKSectionRingEquiv_includeRight C V hV]
  congr 1
  change algebraMap (𝓞 K) K a ⊗ₜ[𝓞 K] (1 : Γ(C.X, V)) =
    (1 : K) ⊗ₜ[𝓞 K] algebraMap (𝓞 K) Γ(C.X, V) a
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

theorem frrZK_isScalarTower_field (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := frrZKArithAlgebra C V
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    IsScalarTower (𝓞 K) K Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) :=
  letI := frrZKArithAlgebra C V
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  IsScalarTower.of_algebraMap_eq fun a => (frrZK_scalar_compat C V hV a).symm

/-- **`Γ(X_K, ι⁻¹ V) = K ⊗[𝓞 K] Γ(X, V)`** as an `Algebra.IsPushout` (FRR's
`complexFibreAffine_isPushout` with `Spec K` in place of `Spec ℂ`). -/
theorem frrZK_isPushout (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := frrZKFibreAlgebra C V
    letI := frrZKArithAlgebra C V
    letI := frrZKScalarAlgebra C V
    letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
    haveI := frrZK_isScalarTower_arith C V
    haveI := frrZK_isScalarTower_field C V hV
    Algebra.IsPushout (𝓞 K) K Γ(C.X, V) Γ(genericFibre C, genericFibreι C ⁻¹ᵁ V) := by
  letI := frrZKFibreAlgebra C V
  letI := frrZKArithAlgebra C V
  letI := frrZKScalarAlgebra C V
  letI := (frrZKBase C (genericFibreι C ⁻¹ᵁ V)).toAlgebra
  haveI := frrZK_isScalarTower_arith C V
  haveI := frrZK_isScalarTower_field C V hV
  refine ⟨IsBaseChange.of_equiv (frrZKSectionAlgEquiv C V hV).toLinearEquiv fun b => ?_⟩
  exact frrZKSectionRingEquiv_includeRight C V hV b

end ArithCoh.Deligne.FRR
