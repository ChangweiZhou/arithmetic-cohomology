module

public import RequestProject.Archimedean.ComplexFibreChartTensor
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# Normalized base change of the original standard-chart ideal

The quotient map is the actual section map of `C.embedding`. Its target is
flat over the arithmetic base by `C.flat`. Thus the canonical tensor-kernel
comparison is an equivalence. The final inclusion triangle records its
normalization on every element, not merely on a chosen frame.

This owner does not yet identify the tensor-product kernel with the sheaf
kernel of the actual complex embedding.
-/

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreChartIdealBaseChange

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

abbrev Ambient := Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
  ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)

abbrev Curve := Γ(C.X, C.curveStandardOpen i)

local instance ambientAlgebra : Algebra (𝓞 K) (Ambient C i) :=
  (ArithCoh.Projective.standardChartScalar (𝓞 K) C.dimension i).toAlgebra
local instance curveAlgebra : Algebra (𝓞 K) (Curve C i) :=
  complexFibreCurveChartAlgebra C i
local instance quotientAlgebra : Algebra (Ambient C i) (Curve C i) :=
  (C.embedding.app (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)).hom.toAlgebra
local instance quotientTower : IsScalarTower (𝓞 K) (Ambient C i) (Curve C i) :=
  IsScalarTower.of_algebraMap_eq' (C.curveSectionPullback_standardChartScalar i).symm

/-- Flatness uses the original geometric structure map and its actual chart. -/
theorem curve_flat : Module.Flat (𝓞 K) (Curve C i) := by
  haveI : Flat C.f := C.flat
  have h : Flat (Spec.map (CommRingCat.ofHom (C.curveChartScalar i))) := by
    rw [curveChartScalar_spec]
    infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp h

/-- The original ideal is the kernel of the original embedding's section map. -/
abbrev originalIdeal := RingHom.ker (algebraMap (Ambient C i) (Curve C i))

/-- The base-changed original quotient map, with the complex factor first. -/
abbrev quotient :
    letI := complexFibreChartComplexAlgebra σ
    ℂ ⊗[𝓞 K] Ambient C i →ₐ[ℂ] ℂ ⊗[𝓞 K] Curve C i := by
  letI := complexFibreChartComplexAlgebra σ
  exact Algebra.TensorProduct.map (.id ℂ ℂ) (IsScalarTower.toAlgHom (𝓞 K) (Ambient C i) (Curve C i))

abbrev tensorIdeal :
    letI := complexFibreChartComplexAlgebra σ
    Ideal (ℂ ⊗[𝓞 K] Ambient C i) := by
  letI := complexFibreChartComplexAlgebra σ
  exact RingHom.ker (quotient C σ i)

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Canonical ideal base change, with no supplied ideal or determinant comparison. -/
def idealEquiv :
    letI := complexFibreChartComplexAlgebra σ
    ((ℂ ⊗[𝓞 K] Ambient C i) ⊗[Ambient C i] originalIdeal C i) ≃ₗ[ℂ ⊗[𝓞 K] Ambient C i]
      tensorIdeal C σ i := by
  letI := complexFibreChartComplexAlgebra σ
  haveI : Module.Flat (𝓞 K) (Curve C i) := curve_flat C i
  exact (Algebra.kerTensorProductMapIdToAlgHomEquiv (𝓞 K)
    (Ambient C i) (Curve C i) ℂ (C.curveSectionPullback_surjective i)).symm

/-- Literal normalization on original ideal generators. -/
theorem idealEquiv_tmul (x : ℂ) (y : Ambient C i) (z : originalIdeal C i) :
    letI := complexFibreChartComplexAlgebra σ
    ((idealEquiv C σ i) ((x ⊗ₜ[𝓞 K] y) ⊗ₜ[Ambient C i] z)).1 =
      x ⊗ₜ[𝓞 K] (y * z.1) := by
  letI := complexFibreChartComplexAlgebra σ
  haveI : Module.Flat (𝓞 K) (Curve C i) := curve_flat C i
  exact Algebra.kerTensorProductMapIdToAlgHomEquiv_symm_apply
    (R := 𝓞 K) (A := ℂ) (Ambient C i) (Curve C i)
    (C.curveSectionPullback_surjective i) x y z

/-- The original ideal inclusion, extended to the actual tensor-product ring. -/
def extendedInclusion :
    letI := complexFibreChartComplexAlgebra σ
    ((ℂ ⊗[𝓞 K] Ambient C i) ⊗[Ambient C i] originalIdeal C i) →ₗ[ℂ ⊗[𝓞 K] Ambient C i]
      ℂ ⊗[𝓞 K] Ambient C i := by
  letI := complexFibreChartComplexAlgebra σ
  exact (AlgebraTensorModule.rid (Ambient C i) (ℂ ⊗[𝓞 K] Ambient C i)
    (ℂ ⊗[𝓞 K] Ambient C i)).toLinearMap.comp
      (AlgebraTensorModule.lTensor (ℂ ⊗[𝓞 K] Ambient C i)
        (ℂ ⊗[𝓞 K] Ambient C i) (originalIdeal C i).subtype)

/-- The equivalence intertwines the actual kernel inclusion and extended
original inclusion on all elements. This fixes its scalar normalization. -/
theorem idealEquiv_inclusion :
    letI := complexFibreChartComplexAlgebra σ
    (tensorIdeal C σ i).subtype.comp (idealEquiv C σ i).toLinearMap =
      extendedInclusion C σ i := by
  letI := complexFibreChartComplexAlgebra σ
  let lhs := (tensorIdeal C σ i).subtype.comp (idealEquiv C σ i).toLinearMap
  change lhs = extendedInclusion C σ i
  apply AlgebraTensorModule.ext
  intro x z
  change lhs (x ⊗ₜ[Ambient C i] z) = extendedInclusion C σ i (x ⊗ₜ[Ambient C i] z)
  induction x with
  | zero => simp only [zero_tmul, LinearMap.map_zero]
  | add x y hx hy => simp only [add_tmul, LinearMap.map_add, hx, hy]
  | tmul x y =>
    change ((idealEquiv C σ i) ((x ⊗ₜ[𝓞 K] y) ⊗ₜ[Ambient C i] z)).1 = _
    rw [idealEquiv_tmul]
    change x ⊗ₜ[𝓞 K] (y * z.1) = z.1 • (x ⊗ₜ[𝓞 K] y)
    change x ⊗ₜ[𝓞 K] (y * z.1) = ((1 : ℂ) ⊗ₜ[𝓞 K] z.1) * (x ⊗ₜ[𝓞 K] y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm y z.1]

end ArithCoh.Archimedean.ComplexFibreChartIdealBaseChange
