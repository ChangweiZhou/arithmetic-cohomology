module

public import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalEquation
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The actual diagonal ideal specialized at a chosen-chart point

The second tensor factor is evaluated by the original scheme point. The
image of the diagonal multiplication kernel is exactly the kernel of that
point evaluation. The same map sends the actual coordinate difference to
the original regular section minus its value at the parameter point.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "A" => SectionRing C σ hSmooth p
local instance sliceSectionAlgebra : Algebra ℂ A :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen

/-- The actual affine slice fixing the second point at coordinate `a`. -/
def diagonalSlice (a : ℂ) : (A ⊗[ℂ] A) →ₐ[ℂ] A :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ A)
    ((Algebra.ofId ℂ A).comp (evaluation C σ hSmooth p a))
    (fun _ _ => Commute.all _ _)

theorem diagonalSlice_tmul (a : ℂ) (s t : A) :
    diagonalSlice C σ hSmooth p a (s ⊗ₜ[ℂ] t) =
      s * algebraMap ℂ A (evaluation C σ hSmooth p a t) := rfl

/-- The first tensor inclusion is a section of the actual slice map. -/
theorem diagonalSlice_surjective (a : ℂ) :
    Function.Surjective (diagonalSlice C σ hSmooth p a) := by
  intro s
  exact ⟨s ⊗ₜ[ℂ] (1 : A), by simp only [diagonalSlice_tmul, map_one, mul_one]⟩

/-- On the diagonal the slice evaluation agrees with the genuine
multiplication map, including the geometric scalar structure. -/
theorem evaluation_comp_diagonalSlice (a : ℂ) :
    (evaluation C σ hSmooth p a).comp (diagonalSlice C σ hSmooth p a) =
      (evaluation C σ hSmooth p a).comp (Algebra.TensorProduct.lmul' ℂ (S := A)) := by
  apply AlgHom.toLinearMap_injective
  apply TensorProduct.ext'
  intro s t
  change evaluation C σ hSmooth p a
      (s * algebraMap ℂ A (evaluation C σ hSmooth p a t)) =
    evaluation C σ hSmooth p a (s * t)
  simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]

/-- The literal image of the actual diagonal ideal is the actual point
evaluation ideal; no ideal comparison is assumed. -/
theorem diagonalSlice_map_diagonalKernel (a : ℂ) :
    Ideal.map (diagonalSlice C σ hSmooth p a).toRingHom
      (RingHom.ker (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom) =
      RingHom.ker (evaluation C σ hSmooth p a).toRingHom := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change evaluation C σ hSmooth p a (diagonalSlice C σ hSmooth p a x) = 0
    have he := congrArg (fun e : (A ⊗[ℂ] A) →ₐ[ℂ] ℂ => e x)
      (evaluation_comp_diagonalSlice C σ hSmooth p a)
    change evaluation C σ hSmooth p a (diagonalSlice C σ hSmooth p a x) =
      evaluation C σ hSmooth p a (Algebra.TensorProduct.lmul' ℂ x) at he
    have hx0 : Algebra.TensorProduct.lmul' ℂ (S := A) x = 0 := RingHom.mem_ker.mp hx
    rw [he, hx0, map_zero]
  · intro s hs
    apply (Ideal.mem_map_iff_of_surjective (diagonalSlice C σ hSmooth p a).toRingHom
      (diagonalSlice_surjective C σ hSmooth p a)).mpr
    refine ⟨s ⊗ₜ[ℂ] (1 : A) - (1 : A) ⊗ₜ[ℂ] s, ?_, ?_⟩
    · change Algebra.TensorProduct.lmul' ℂ (S := A)
        (s ⊗ₜ[ℂ] (1 : A) - (1 : A) ⊗ₜ[ℂ] s) = 0
      simp only [map_sub, Algebra.TensorProduct.lmul'_apply_tmul,
        mul_one, one_mul, sub_self]
    · change diagonalSlice C σ hSmooth p a
        (s ⊗ₜ[ℂ] (1 : A) - (1 : A) ⊗ₜ[ℂ] s) = s
      have hs0 : evaluation C σ hSmooth p a s = 0 := RingHom.mem_ker.mp hs
      simp only [map_sub, diagonalSlice_tmul, map_one, mul_one, one_mul,
        hs0, map_zero, sub_zero]

/-- Specialization retains the original algebraic coordinate section. -/
theorem diagonalSlice_diagonalEquation (a : ℂ) :
    diagonalSlice C σ hSmooth p a (diagonalEquation C σ hSmooth p) =
      (d).coordinate - algebraMap ℂ A (evaluation C σ hSmooth p a (d).coordinate) := by
  simp only [diagonalEquation, map_sub, diagonalSlice_tmul, map_one, mul_one, one_mul]

/-- On the actual coordinate domain the specialized section evaluates to
`z-a`, with the same centering convention as the original chart. -/
theorem evaluation_diagonalSlice_diagonalEquation {z a : ℂ}
    (hz : z ∈ (d).chart.target) (ha : a ∈ (d).chart.target) :
    evaluation C σ hSmooth p z
        (diagonalSlice C σ hSmooth p a (diagonalEquation C σ hSmooth p)) = z - a := by
  have he : evaluation C σ hSmooth p z
      (diagonalSlice C σ hSmooth p a (diagonalEquation C σ hSmooth p)) =
      evaluationTensor C σ hSmooth p (z, a) (diagonalEquation C σ hSmooth p) := by
    simp only [diagonalEquation, map_sub, diagonalSlice_tmul,
      evaluationTensor_tmul, map_mul, map_one, mul_one, one_mul, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply]
  exact he.trans (evaluationTensor_diagonalEquation C σ hSmooth p hz ha)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
