module

public import RequestProject.Archimedean.ThetaFamily.AbelCharacterResidual

/-! A zero actual Dolbeault class makes its genuine period-character cocycle a
coboundary of real constants. Loop recovery is a separate subsequent step. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelCharacterKernelTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Scalar cancellation of the proved actual line-section coboundary. -/
theorem abelCharacterRealPotential_coboundary (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (i j : ↥D.disks) (q : ↥(D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j)) :
    χ (abelPeriodTransition C σ hSmooth p i.val.outer j.val.outer q) =
      abelCharacterRealPotential C σ hSmooth D p χ j ⟨q.val, q.property.2⟩ -
        abelCharacterRealPotential C σ hSmooth D p χ i ⟨q.val, q.property.1⟩ := by
  let a := i.val.outer.chart
  let z := (φ a) q.val
  have hq : q.val ∈ (φ a).source := q.property.1.1
  have hz : z ∈ (complexFibreOpenLineFrameChart C σ hSmooth O
      (D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j) a).target := by
    refine ⟨(φ a).map_source hq, ?_⟩
    change (φ a).symm ((φ a) q.val) ∈ D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j
    rw [(φ a).left_inv hq]
    exact q.property
  have H := congrArg (fun f => f.val a ⟨z, hz⟩)
    (abelCharacterPrimitive_coboundary C σ hSmooth D p χ i j)
  change (abelCharacterCochain C σ hSmooth p χ i.val.outer j.val.outer).val a ⟨z, hz⟩ =
    (abelCharacterPrimitive C σ hSmooth D p χ j).val a ⟨z, hz.1, hz.2.2⟩ -
      (abelCharacterPrimitive C σ hSmooth D p χ i).val a ⟨z, hz.1, hz.2.1⟩ at H
  rw [abelCharacterCochain_apply, abelCharacterPrimitive_coefficient,
    abelCharacterPrimitive_coefficient] at H
  have H' : complexFibreCanonicalUnitCoefficient C σ hSmooth a z *
      (χ (abelPeriodTransition C σ hSmooth p i.val.outer j.val.outer q) : ℂ) =
    complexFibreCanonicalUnitCoefficient C σ hSmooth a z *
      ((abelCharacterRealPotential C σ hSmooth D p χ j ⟨q.val, q.property.2⟩ -
        abelCharacterRealPotential C σ hSmooth D p χ i ⟨q.val, q.property.1⟩ : ℝ) : ℂ) := by
    simpa only [z, (φ a).left_inv hq, Complex.ofReal_sub, mul_sub] using H
  exact Complex.ofReal_injective (mul_left_cancel₀
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth a z hz.1) H')

/-- Constants are derived from the actual zero class, without a constant-cocycle
or global primitive premise. -/
theorem abelCharacterDolbeaultClass_zero_constants (D : AbelSmoothDiskCover C σ hSmooth)
    (p : ComplexRationalPoint C σ) (χ : abelIntegralPeriods C σ hSmooth p →ₗ[ℤ] ℝ)
    (hχ : abelCharacterDolbeaultClass C σ hSmooth D p χ = 0) :
    ∃ c : ↥D.disks → ℝ, ∀ (i j : ↥D.disks)
      (q : ↥(D.opens C σ hSmooth i ⊓ D.opens C σ hSmooth j)),
      χ (abelPeriodTransition C σ hSmooth p i.val.outer j.val.outer q) = c j - c i := by
  obtain ⟨s, hr⟩ := abelCharacterDolbeaultClass_zero_residuals C σ hSmooth D p χ hχ
  choose c hc using abelCharacterResidual_eq_constant C σ hSmooth D p χ s hr
  refine ⟨fun i => (c i).re, ?_⟩
  intro i j q
  have hi := congrArg Complex.re (hc i ⟨q.val, q.property.1⟩)
  have hj := congrArg Complex.re (hc j ⟨q.val, q.property.2⟩)
  simp only [Complex.sub_re, Complex.ofReal_re] at hi hj
  rw [abelCharacterRealPotential_coboundary C σ hSmooth D p χ i j q]
  linarith

end ArithCoh.Archimedean.ThetaFamily
