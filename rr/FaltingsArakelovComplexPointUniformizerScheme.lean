import RequestProject.Jorgenson.OmegaAdjKaehler.AffineSections
import RequestProject.Deligne.FRR.CPUPoint

/-! # M5b-CPU: unramifiedness of `X_σ → X` at complex points, on FRR's complex fibre (worker wF3)

FRR's `complexFibre C σ` instance of `ArithCoh.Deligne.FRR.frrCPU_point_uniformizer`
(`RequestProject/Deligne/FRR/CPUPoint.lean`, ours, compiled against Mathlib), with
`R = 𝓞 K`, `Ω = ℂ`, `f = C.f`, `ι = complexFibreι C σ`, `p = complexFibreMap C σ`:
* `frrCPU_complexFibre_isAffineHom`: `complexFibreι` is affine (two base changes of `Spec` maps);
* `frrCPU_complexFibre_adjoin`: `Γ(X_σ, ι⁻¹ V)` is generated over `ℂ` by `ι^♯ Γ(C.X, V)` (FRR's
  `complexFibreAffine_isPushout`);
* **`frrCPU_complexPointUniformizer`**: FRR's `ArakelovComplexPointUniformizer C` at one
  `(σ, y, U, π)`, with the centre written as `(toArithmetic C σ y).base (closedPoint ℂ)`
  (FRR's `arakelovComplexPointCenter C σ y`, by definition). Inputs used from `C`: `C.proper`
  (finite type), `C.relDimOne` at the generic point of `Spec 𝓞 K`, `IsIntegral C.X`.
Compiled against byte-identical copies of FRR's `AffineSections` closure.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Jorgenson.OmegaAdjKaehler

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

instance frrCPU_complexFibre_isAffineHom : IsAffineHom (complexFibreι C σ) := by
  unfold complexFibreι complexFibreToGeneric genericFibreι complexEmbeddingMap genericBaseMap
  have h₁ : IsAffineHom (CategoryTheory.Limits.pullback.fst (genericFibreMap C)
      (Spec.map (CommRingCat.ofHom σ))) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  have h₂ : IsAffineHom (CategoryTheory.Limits.pullback.fst C.f
      (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  exact MorphismProperty.comp_mem (W := @IsAffineHom) _ _ h₁ h₂

/-- `Γ(X_σ, ι⁻¹ V) = ℂ ⊗ Γ(C.X, V)` is generated over `ℂ` by the pull-backs. -/
theorem frrCPU_complexFibre_adjoin (V : C.X.Opens) (hV : IsAffineOpen V) :
    letI := (frrCPUScalarMap (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ V)).toAlgebra
    Algebra.adjoin ℂ (Set.range ((complexFibreι C σ).app V).hom) = ⊤ := by
  letI := fibreSectionAlgebra C σ V
  letI := fibreArithAlgebra C σ V
  letI : Algebra (𝓞 K) Γ(C.X, V) := affineScalarAlgebra C V
  letI : Algebra (𝓞 K) ℂ := complexFibreChartComplexAlgebra σ
  letI := affineSectionAlgebra (complexFibreMap C σ) (complexFibreι C σ ⁻¹ᵁ V)
  haveI := complexFibreAffine_isScalarTower_arith C σ V
  haveI := complexFibreAffine_isScalarTower_complex C σ V hV
  have hP := (complexFibreAffine_isPushout C σ V hV).out
  rw [eq_top_iff]
  intro x _
  refine hP.inductionOn x _ (Subalgebra.zero_mem _) (fun m => Algebra.subset_adjoin ⟨m, rfl⟩)
    (fun s n hn => Subalgebra.smul_mem _ hn s) (fun _ _ h₁ h₂ => Subalgebra.add_mem _ h₁ h₂)

variable [IsIntegral C.X]

/-- **FRR's `ArakelovComplexPointUniformizer C` at `(σ, y, U, π)`.** -/
theorem frrCPU_complexPointUniformizer (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (hU : (ComplexRationalPoint.toArithmetic C σ y).base
      (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ U) (π : Γ(C.X, U))
    (hm : IsLocalRing.maximalIdeal (C.X.presheaf.stalk
        ((ComplexRationalPoint.toArithmetic C σ y).base
          (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) =
      Ideal.span {C.X.presheaf.germ U _ hU π})
    (hπ : C.X.presheaf.germ U _ hU π ≠ 0) :
    ∃ (W : (complexFibre C σ).Opens) (hW : IsAffineOpen W) (hWU : W ≤ complexFibreι C σ ⁻¹ᵁ U),
      y.val default ∈ W ∧
        (y.val).ker.ideal ⟨W, hW⟩ = Ideal.span {(complexFibreι C σ).appLE U W hWU π} := by
  haveI : IsProper C.f := C.proper
  obtain ⟨W, hW, hWU, hyW, hI⟩ := frrCPU_point_uniformizer (R := 𝓞 K) σ C.f (complexFibreι C σ)
    (complexFibreMap C σ) (C.relDimOne _).le
    ((complexFibre_arithmetic_condition C σ).trans (by rw [complexArithmeticBaseMap_eq_spec]))
    (frrCPU_complexFibre_adjoin C σ) y.val y.2 U hU π hm hπ
  exact ⟨W, hW, hWU, hyW _, hI⟩

end ArithCoh.Deligne.FRR
