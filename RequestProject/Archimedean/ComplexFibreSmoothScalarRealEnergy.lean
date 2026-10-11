module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarGreenIdentity
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian

/-!
# Real projection contracts the actual global smooth scalar dbar energy

The original global smooth real projection is a contraction for the genuine
scalar-form completion norm. Its proof uses the actual compact-surface Green
identity and the actual scalar Laplacian's commutation with real projection.
The common real integral is `Re(f) * Re(L f)` against the original global area
measure. Cauchy--Schwarz then gives the contraction for the literal finite-
partition scalar dbar energy.

This is a statement about original global smooth scalars and their actual
form-completion images. It neither assumes a completed real-part graph map
nor bounds a general complex gradient pointwise by its dbar derivative.
The exact accepted inputs are published on Wentworth or in the approved Faltings Green closure.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance smoothScalarRealEnergyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance smoothScalarRealEnergyPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance smoothScalarRealEnergyPointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "R" => complexFibreSmoothScalarRealPart C σ hSmooth
local notation "D" => complexFibreGlobalScalarDbar C σ hSmooth
local notation "B" => complexFibreSmoothScalarFormToL2 C σ hSmooth P
local notation "L" => complexFibreSmoothScalarLaplacian C σ hSmooth A

/-- Taking the real part of the actual global Green identity against the
original smooth real projection gives the literal real scalar area integral. -/
theorem complexFibreSmoothScalarRealPart_dbar_re_inner
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (⟪B (D (R f)), B (D g)⟫_ℂ).re =
      ∫ p, (f.val p).re * ((L g).val p).re ∂μ := by
  have hInt : Integrable (fun p => star ((R f).val p) * (L g).val p) μ :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) P A _
      ((complexFibreSmoothScalar_continuous C σ hSmooth (R f)).star.mul
        (complexFibreSmoothScalar_continuous C σ hSmooth (L g)))
  calc
    _ = (∫ p, star ((R f).val p) * (L g).val p ∂μ).re := by
      rw [complexFibreSmoothScalarFormToL2_inner,
        complexFibreSmoothScalarLaplacian_green_integral]
    _ = ∫ p, (star ((R f).val p) * (L g).val p).re ∂μ :=
      (integral_re hInt).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with p
      have hRe : ((R f).val p).re = (f.val p).re := rfl
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, complexFibreSmoothScalarRealPart_im, hRe,
        neg_zero, zero_mul, sub_zero]

-- The degree-one norm and energy do not mention the auxiliary smooth area
-- density in their statements, but the proof uses its genuine Green identity.
include A

/-- The real projected differential has squared norm equal to its real
mixed pairing with the original differential, in the genuine form completion. -/
theorem complexFibreSmoothScalarRealPart_dbar_norm_sq_eq_re_inner
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖B (D (R f))‖ ^ 2 = (⟪B (D (R f)), B (D f)⟫_ℂ).re := by
  calc
    _ = (⟪B (D (R f)), B (D (R f))⟫_ℂ).re :=
      norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = ∫ p, (f.val p).re * ((L (R f)).val p).re ∂μ :=
      complexFibreSmoothScalarRealPart_dbar_re_inner C σ hSmooth P A f (R f)
    _ = ∫ p, (f.val p).re * ((L f).val p).re ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [complexFibreSmoothScalarLaplacian_realPart C σ hSmooth A f,
        complexFibreSmoothScalarRealPart_apply, Complex.ofReal_re]
    _ = _ :=
      (complexFibreSmoothScalarRealPart_dbar_re_inner C σ hSmooth P A f f).symm

/-- Real projection contracts the norm of the actual smooth dbar image in
the independently constructed scalar-form Hilbert completion. -/
theorem complexFibreSmoothScalarRealPart_dbar_norm_le
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖B (D (R f))‖ ≤ ‖B (D f)‖ := by
  have h := re_inner_le_norm (𝕜 := ℂ) (B (D (R f))) (B (D f))
  change (⟪B (D (R f)), B (D f)⟫_ℂ).re ≤ ‖B (D (R f))‖ * ‖B (D f)‖ at h
  rw [← complexFibreSmoothScalarRealPart_dbar_norm_sq_eq_re_inner
    C σ hSmooth P A f] at h
  by_cases hzero : ‖B (D (R f))‖ = 0
  · rw [hzero]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [pow_two] using h)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero))

/-- The squared genuine scalar-form norm is also contracted. -/
theorem complexFibreSmoothScalarRealPart_dbar_norm_sq_le
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖B (D (R f))‖ ^ 2 ≤ ‖B (D f)‖ ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    (complexFibreSmoothScalarRealPart_dbar_norm_le C σ hSmooth P A f)

/-- The original literal chart-integral dbar energy decreases under the
original global smooth real projection. No abstract energy compatibility
hypothesis or completed real-part graph operator is supplied by the caller. -/
theorem complexFibreScalarDbarEnergy_realPart_le
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarDbarEnergy C σ hSmooth P (R f) ≤
      complexFibreScalarDbarEnergy C σ hSmooth P f := by
  rw [← complexFibreSmoothScalarDbar_norm_sq C σ hSmooth P (R f),
    ← complexFibreSmoothScalarDbar_norm_sq C σ hSmooth P f]
  exact complexFibreSmoothScalarRealPart_dbar_norm_sq_le C σ hSmooth P A f

end ArithCoh.Archimedean
