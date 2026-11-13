module

public import RequestProject.Archimedean.ThetaFamily.AbelSmoothDiskCover

/-! The existing explicit smooth Čech contraction is applied to the genuine
period-character cocycle, retaining its real scalar potential. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterPrimitiveTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The actual weighted Čech primitive, on the actual disk open. -/
def abelCharacterPrimitive (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O
      (D.opens C σ hSmooth i) :=
  complexFibreSmoothLineCechPrimitive C σ hSmooth O
    (D.opens C σ hSmooth) D.weight D.smooth D.support
    (fun i j => abelCharacterCochain C σ hSmooth p χ i.val.outer j.val.outer) i

theorem abelCharacterPrimitive_coboundary (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i j : ↥D.disks) :
    abelCharacterCochain C σ hSmooth p χ i.val.outer j.val.outer =
      complexFibreOpenLineZeroRestrict C σ hSmooth O inf_le_right
        (abelCharacterPrimitive C σ hSmooth D p χ j) -
      complexFibreOpenLineZeroRestrict C σ hSmooth O inf_le_left
        (abelCharacterPrimitive C σ hSmooth D p χ i) := by
  have H := complexFibreSmoothLineCechPrimitive_coboundary C σ hSmooth O
    (D.opens C σ hSmooth) D.weight D.smooth D.support D.sum_one
    (fun i j => abelCharacterCochain C σ hSmooth p χ i.val.outer j.val.outer)
    (abelCharacterCochain_cocycle C σ hSmooth p χ (fun (i : ↥D.disks) => i.val.outer)) i j
  exact H

/-- The real scalar potential of the same explicit weighted sum. -/
def abelCharacterRealPotential (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) (q : D.opens C σ hSmooth i) : ℝ := by
  classical
  exact -∑ j : ↥D.disks, if hj : q.val ∈ D.opens C σ hSmooth j then
    D.weight j q.val * χ (abelPeriodTransition C σ hSmooth p i.val.outer j.val.outer
      ⟨q.val, q.property, hj⟩) else 0

/-- Every actual coefficient is the canonical unit times this real potential. -/
theorem abelCharacterPrimitive_coefficient (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i : ↥D.disks) (a : ComplexFibreLineFrameChartIndex C σ O)
    (z : ↥(complexFibreOpenLineFrameChart C σ hSmooth O
      (D.opens C σ hSmooth i) a).target) :
    (abelCharacterPrimitive C σ hSmooth D p χ i).val a z =
      complexFibreCanonicalUnitCoefficient C σ hSmooth a z.val *
        (abelCharacterRealPotential C σ hSmooth D p χ i
          ⟨(complexFibreLineFrameChart C σ hSmooth O a).symm z.val, z.property.2⟩ : ℂ) := by
  classical
  let x := (complexFibreLineFrameChart C σ hSmooth O a).symm z.val
  change complexFibreSmoothLineZeroEval C σ hSmooth O (D.opens C σ hSmooth i) a z
    (abelCharacterPrimitive C σ hSmooth D p χ i) = _
  simp only [abelCharacterPrimitive, complexFibreSmoothLineCechPrimitive, map_neg, map_sum]
  simp only [abelCharacterRealPotential, Complex.ofReal_neg, Complex.ofReal_sum, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (complexFibreLineZeroSupportedExtend C σ hSmooth O
    (D.opens C σ hSmooth i) (D.opens C σ hSmooth j) (D.weight j) (D.smooth j) (D.support j)
    (abelCharacterCochain C σ hSmooth p χ i.val.outer j.val.outer)).val a z = _
  by_cases hj : x ∈ D.opens C σ hSmooth j
  · rw [complexFibreLineZeroSupportedExtend_apply_of_mem C σ hSmooth O _ _ _ _ _ _ a z hj,
      dif_pos hj, abelCharacterCochain_apply, Complex.ofReal_mul]
    change (D.weight j x : ℂ) * (_ * _) = _ * ((D.weight j x : ℂ) * _)
    exact mul_left_comm _ _ _
  · rw [complexFibreLineZeroSupportedExtend_apply_of_not_mem C σ hSmooth O _ _ _ _ _ _ a z hj,
      dif_neg hj, Complex.ofReal_zero, mul_zero]

end ArithCoh.Archimedean.ThetaFamily
