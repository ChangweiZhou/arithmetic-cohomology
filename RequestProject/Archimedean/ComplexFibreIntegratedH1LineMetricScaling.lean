module

public import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric
public import RequestProject.Archimedean.ComplexFibreLineMetricScalingWeakH1

/-! Constant line-metric transport of the actual original H1 metric.

The normalized weak quotient unitary is natural for the original smooth and
Dolbeault comparison maps, with the same reciprocal-square-root factor as
on smooth forms. Consequently the literal identity of original Dolbeault
homology has norm factor sqrt d. This compatibility is proved from the
original smooth-form embedding and the actual transported derivative range. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedH1LineMetricScalingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "D0" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H
local notation "D1" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A Hd
local notation "B0" => LinearMap.range (ContinuousLinearMap.toLinearMap D0)
local notation "B1" => LinearMap.range (ContinuousLinearMap.toLinearMap D1)
local notation "H10" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "H11" => ComplexFibreIntegratedH1 C σ hSmooth L P A Hd
local notation "qI" => complexFibreIntegratedWeakL2H1LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "alpha" => (Real.sqrt d : ℂ)⁻¹

local instance integratedH1LineMetricScalingSmoothAddCommGroup :
    AddCommGroup (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance integratedH1LineMetricScalingSmoothHasQuotient :
    HasQuotient (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
      (Submodule ℂ (complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)) :=
  Submodule.hasQuotient

/-- Naturality on the entire original smooth cokernel follows on each smooth
representative from the proved action of the completed form unitary. -/
theorem complexFibreOpenSmoothH1WeakEquiv_lineMetricScale_naturality
    (q : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ ⧸
      LinearMap.range (complexFibreOpenLineDbar C σ hSmooth L ⊤)) :
    qI (complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A H q) =
      alpha • complexFibreOpenSmoothH1WeakEquiv C σ hSmooth L P A Hd q := by
  induction q using Submodule.Quotient.induction_on with
  | _ form =>
    change qI ((B0).mkQ (complexFibreSmoothFormToL2 C σ hSmooth L P H form)) =
      alpha • (B1).mkQ (complexFibreSmoothFormToL2 C σ hSmooth L P Hd form)
    rw [complexFibreIntegratedWeakL2H1LineMetricScaleUnitary_mk,
      complexFibreFormL2LineMetricScaleUnitary_onOriginal, map_smul]

/-- The same normalization is natural on the actual original Dolbeault
homology; its inverse smooth comparison is independent of all metric choices. -/
theorem complexFibreDolbeaultH1WeakEquiv_lineMetricScale_naturality
    (u : (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1) :
    qI (complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A H u) =
      alpha • complexFibreDolbeaultH1WeakEquiv C σ hSmooth L P A Hd u := by
  exact complexFibreOpenSmoothH1WeakEquiv_lineMetricScale_naturality
    C σ hSmooth L P A H d hd
      ((LinearEquiv.ofBijective
        (complexFibreOpenSmoothH1ToDolbeaultH1 C σ hSmooth L)
        (complexFibreOpenSmoothH1ToDolbeaultH1_bijective C σ hSmooth L)).symm u)

/-- Canonical transport preserves the original Dolbeault class. -/
def complexFibreIntegratedH1LineMetricScaleEquiv : H10 ≃ₗ[ℂ] H11 :=
  LinearEquiv.refl ℂ ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1)

local notation "e" => complexFibreIntegratedH1LineMetricScaleEquiv C σ hSmooth L P A H d hd

@[simp] theorem complexFibreIntegratedH1LineMetricScaleEquiv_apply (u : H10) :
    e u = u := rfl

theorem complexFibreIntegratedH1EquivWeak_lineMetricScale_naturality (u : H10) :
    qI (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u) =
      alpha • complexFibreIntegratedH1EquivWeak C σ hSmooth L P A Hd (e u) :=
  complexFibreDolbeaultH1WeakEquiv_lineMetricScale_naturality
    C σ hSmooth L P A H d hd u

/-- Removing the normalization recovers the class-preserving weak comparison. -/
theorem complexFibreIntegratedH1EquivWeak_lineMetricScale_eq_sqrt_smul (u : H10) :
    complexFibreIntegratedH1EquivWeak C σ hSmooth L P A Hd (e u) =
      (Real.sqrt d : ℂ) • qI (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u) := by
  rw [complexFibreIntegratedH1EquivWeak_lineMetricScale_naturality, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'), one_smul]

/-- The actual class-preserving H1 norm factor is sqrt d. -/
theorem complexFibreIntegratedH1LineMetricScaleEquiv_norm (u : H10) :
    ‖e u‖ = Real.sqrt d * ‖u‖ := by
  rw [complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A Hd,
    complexFibreIntegratedH1EquivWeak_lineMetricScale_eq_sqrt_smul,
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), (qI).norm_map,
    ← complexFibreIntegratedH1_norm_eq_weak C σ hSmooth L P A H]

/-- Normalization of the literal class identity is now proved unitary. -/
def complexFibreIntegratedH1LineMetricScaleUnitary : H10 ≃ₗᵢ[ℂ] H11 where
  toLinearEquiv := (e).trans
    (LinearEquiv.smulOfNeZero ℂ H11 alpha
      (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne')))
  norm_map' u := by
    change ‖alpha • e u‖ = ‖u‖
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),
      complexFibreIntegratedH1LineMetricScaleEquiv_norm C σ hSmooth L P A H d hd u,
      ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hd).ne', one_mul]

theorem complexFibreIntegratedH1LineMetricScaleUnitary_apply (u : H10) :
    complexFibreIntegratedH1LineMetricScaleUnitary C σ hSmooth L P A H d hd u =
      alpha • e u := rfl

/-- The cohomology unitary agrees with the already constructed actual weak
quotient unitary under the original comparison, with no compatibility premise. -/
theorem complexFibreIntegratedH1LineMetricScaleUnitary_weak (u : H10) :
    complexFibreIntegratedH1EquivWeak C σ hSmooth L P A Hd
      (complexFibreIntegratedH1LineMetricScaleUnitary C σ hSmooth L P A H d hd u) =
      qI (complexFibreIntegratedH1EquivWeak C σ hSmooth L P A H u) := by
  rw [complexFibreIntegratedH1LineMetricScaleUnitary_apply, map_smul]
  exact (complexFibreIntegratedH1EquivWeak_lineMetricScale_naturality
    C σ hSmooth L P A H d hd u).symm

/-- This is the degree-one input for the genuine top-exterior/dual determinant
homothety. The dual degree-one factor is inverted downstream. -/
theorem complexFibreIntegratedH1LineMetricScaleEquiv_eq_sqrt_smul (u : H10) :
    e u = (Real.sqrt d : ℂ) •
      complexFibreIntegratedH1LineMetricScaleUnitary C σ hSmooth L P A H d hd u := by
  rw [complexFibreIntegratedH1LineMetricScaleUnitary_apply, smul_smul,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hd).ne'), one_smul]

end ArithCoh.Archimedean
