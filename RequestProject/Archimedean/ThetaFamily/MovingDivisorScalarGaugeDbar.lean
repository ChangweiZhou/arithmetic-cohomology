import RequestProject.Archimedean.ThetaFamily.MovingDivisorOpenUnitScalarValues
import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The differential identity for the actual moving-divisor scalar gauge

Only the genuine canonical unit frame is used to read a scalar potential.
The actual inner and outer sections differentiate to the restriction of the
already constructed global form. Evaluating that original equality at tangent
one supplies the scalar dbar identity; it is never an extra premise.

The integral exponential convention is retained literally: multiplication by
exp(2πi u) changes dbar to dbar − 2πi (α). The concrete representative endpoints
below discharge the potential's differentiability from its original smooth
section. No joint kernel-sheaf inverse or cohomology comparison is asserted.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.ThetaFamily

/-- The ordinary real chain and product rules, used only for the actual
canonical-unit representatives below. -/
private theorem localDbar_exp_mul_sub
    (k : ℂ) {u f : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hf : DifferentiableAt ℝ f z) :
    localDbar (fun w => Complex.exp (k * u w) * f w) z -
        k * localDbar u z * (Complex.exp (k * u z) * f z) =
      Complex.exp (k * u z) * localDbar f z := by
  have he := (hu.hasFDerivAt.const_mul k).cexp
  have hd : localDbar (fun w => Complex.exp (k * u w)) z =
      Complex.exp (k * u z) * (k * localDbar u z) := by
    unfold localDbar
    rw [he.fderiv]
    simp only [map_smul, smul_eq_mul]
  rw [localDbar_mul he.differentiableAt hf, hd]
  ring

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance scalarGaugeDbarPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)
  (a : ℂ) (ha : ‖a‖ < r / 4)
  (b : ComplexRationalPoint C σ)

local notation "j" => complexFibreCanonicalUnitFrameChart C σ b
local notation "Uin" => movingDivisorInnerOpen C σ hSmooth p r hr hsub
local notation "Uout" => movingDivisorOuterOpen C σ hSmooth p r hr hsub
local notation "sin" => movingDivisorInnerSection C σ hSmooth p r hr hsub a ha
local notation "sout" => movingDivisorOuterSection C σ hSmooth p r hr hsub a ha
local notation "α" => movingDivisorGlobalForm C σ hSmooth p r hr hsub a ha
local notation "ψin" => complexFibreOpenLineFrameChart C σ hSmooth O Uin j
local notation "ψout" => complexFibreOpenLineFrameChart C σ hSmooth O Uout j
local notation "k" => ((2 : ℂ) * Real.pi * Complex.I)

/-- The actual inner scalar potential differentiates to the original global
form in every genuine canonical-unit chart. The premise identifies values
of a representative, rather than assuming a differential equation. -/
theorem movingDivisorInnerScalarRepresentative_localDbar
    (u : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψin).target})
    (hu : ∀ w : {w : ℂ // w ∈ (ψin).target}, u w.val = (sin).val j w) :
    localDbar u z.val = (α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1 := by
  have he : (complexFibreOpenLineDbar C σ hSmooth O Uin sin).val j z =
      (α).val j ⟨z.val, z.property.1, mem_univ _⟩ := by
    rw [movingDivisorInnerSection_dbar C σ hSmooth p r hr hsub a ha] <;> rfl
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth O Uin sin
    j u z.val hu z.property] at he
  have h := congrArg (fun v : ℂ →L[ℝ] ℂ => v (1 : ℂ)) he
  simpa only [localDbarForm, form01, ContinuousLinearMap.smul_apply, smul_eq_mul,
    dbarz_apply, star_one, mul_one] using h

/-- The actual outer scalar potential has the same derivative, including
outside the chosen chart; this uses the already proved global section equality. -/
theorem movingDivisorOuterScalarRepresentative_localDbar
    (u : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψout).target})
    (hu : ∀ w : {w : ℂ // w ∈ (ψout).target}, u w.val = (sout).val j w) :
    localDbar u z.val = (α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1 := by
  have he : (complexFibreOpenLineDbar C σ hSmooth O Uout sout).val j z =
      (α).val j ⟨z.val, z.property.1, mem_univ _⟩ := by
    rw [movingDivisorOuterSection_dbar C σ hSmooth p r hr hsub a ha] <;> rfl
  rw [complexFibreOpenLineDbar_apply_of_representative C σ hSmooth O Uout sout
    j u z.val hu z.property] at he
  have h := congrArg (fun v : ℂ →L[ℝ] ℂ => v (1 : ℂ)) he
  simpa only [localDbarForm, form01, ContinuousLinearMap.smul_apply, smul_eq_mul,
    dbarz_apply, star_one, mul_one] using h

/-- The positive exponential inner gauge intertwines the actual twisted dbar
with ordinary dbar, retaining both the minus sign and the factor 2πi. -/
theorem movingDivisorInnerScalarGauge_localDbar
    (u f : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψin).target})
    (hrep : ∀ w : {w : ℂ // w ∈ (ψin).target}, u w.val = (sin).val j w)
    (hu : DifferentiableAt ℝ u z.val) (hf : DifferentiableAt ℝ f z.val) :
    localDbar (fun w => Complex.exp (k * u w) * f w) z.val -
        k * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (Complex.exp (k * u z.val) * f z.val) =
      Complex.exp (k * u z.val) * localDbar f z.val := by
  have h := localDbar_exp_mul_sub k hu hf
  rw [movingDivisorInnerScalarRepresentative_localDbar C σ hSmooth p r hr hsub a ha
    b u z hrep] at h
  exact h

/-- The same actual scalar gauge identity holds on the full outer open in
every canonical-unit chart, with its own representative condition explicit. -/
theorem movingDivisorOuterScalarGauge_localDbar
    (u f : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψout).target})
    (hrep : ∀ w : {w : ℂ // w ∈ (ψout).target}, u w.val = (sout).val j w)
    (hu : DifferentiableAt ℝ u z.val) (hf : DifferentiableAt ℝ f z.val) :
    localDbar (fun w => Complex.exp (k * u w) * f w) z.val -
        k * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (Complex.exp (k * u z.val) * f z.val) =
      Complex.exp (k * u z.val) * localDbar f z.val := by
  have h := localDbar_exp_mul_sub k hu hf
  rw [movingDivisorOuterScalarRepresentative_localDbar C σ hSmooth p r hr hsub a ha
    b u z hrep] at h
  exact h

/-- The concrete inner representative used below is the actual global scalar
value pulled back through this canonical-unit chart. -/
theorem movingDivisorInnerScalarRepresentative_value
    (z : {z : ℂ // z ∈ (ψin).target}) :
    complexFibreOpenLineZeroRepresentative C σ hSmooth O Uin sin j z.val =
      complexFibreOpenUnitScalarValue C σ hSmooth Uin sin
        ⟨(ψin).symm z.val, ((ψin).map_target z.property).2⟩ := by
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth O Uin sin j).2 z).trans
    (complexFibreOpenUnitScalarValue_in_chart C σ hSmooth Uin sin b z).symm

/-- The concrete outer representative is likewise the actual scalar value,
including charts away from the moving point's chosen coordinate neighborhood. -/
theorem movingDivisorOuterScalarRepresentative_value
    (z : {z : ℂ // z ∈ (ψout).target}) :
    complexFibreOpenLineZeroRepresentative C σ hSmooth O Uout sout j z.val =
      complexFibreOpenUnitScalarValue C σ hSmooth Uout sout
        ⟨(ψout).symm z.val, ((ψout).map_target z.property).2⟩ := by
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth O Uout sout j).2 z).trans
    (complexFibreOpenUnitScalarValue_in_chart C σ hSmooth Uout sout b z).symm

/-- For the actual inner potential's chosen canonical-unit representative,
all potential hypotheses are discharged by the original smooth section. -/
theorem movingDivisorInnerUnitScalarGauge_localDbar
    (f : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψin).target})
    (hf : DifferentiableAt ℝ f z.val) :
    let u := complexFibreOpenLineZeroRepresentative C σ hSmooth O Uin sin j
    localDbar (fun w => Complex.exp (k * u w) * f w) z.val -
        k * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (Complex.exp (k * u z.val) * f z.val) =
      Complex.exp (k * u z.val) * localDbar f z.val := by
  dsimp only
  apply movingDivisorInnerScalarGauge_localDbar C σ hSmooth p r hr hsub a ha b
  · exact (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth O Uin sin j).2
  · exact (complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth O Uin sin
      j z.val z.property).differentiableAt (by simp)
  · exact hf

/-- The corresponding concrete outer identity needs no unproved potential
regularity or prescribed dbar relation. -/
theorem movingDivisorOuterUnitScalarGauge_localDbar
    (f : ℂ → ℂ) (z : {z : ℂ // z ∈ (ψout).target})
    (hf : DifferentiableAt ℝ f z.val) :
    let u := complexFibreOpenLineZeroRepresentative C σ hSmooth O Uout sout j
    localDbar (fun w => Complex.exp (k * u w) * f w) z.val -
        k * ((α).val j ⟨z.val, z.property.1, mem_univ _⟩ 1) *
          (Complex.exp (k * u z.val) * f z.val) =
      Complex.exp (k * u z.val) * localDbar f z.val := by
  dsimp only
  apply movingDivisorOuterScalarGauge_localDbar C σ hSmooth p r hr hsub a ha b
  · exact (complexFibreOpenLineZeroRepresentative_spec C σ hSmooth O Uout sout j).2
  · exact (complexFibreOpenLineZeroRepresentative_contDiffAt C σ hSmooth O Uout sout
      j z.val z.property).differentiableAt (by simp)
  · exact hf

end ArithCoh.Archimedean.ThetaFamily
