module

public import RequestProject.Archimedean.ComplexFibreScalarUnitFormL2Equivalence
public import RequestProject.Archimedean.ComplexFibreFormAdjointCutoff

/-!
# Genuine compact scalar-form cutoffs in the original form completion

Divide an actual chart test by the genuine nonvanishing holomorphic unit
coefficient, apply the already bounded original form cutoff, and use the
proved scalar/unit form isometry. The resulting scalar-form coordinate has
literal smooth value a times the original scalar (0,1)-coefficient. Every
cutoff carries its original partition-compact support proof.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormCutoffPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "F" => ComplexFibreScalarFormL2 C σ hSmooth P
local notation "V" => complexFibreScalarUnitFormL2Equiv C σ hSmooth P

/-- Reciprocal smoothness is proved on the actual original frame target. -/
theorem complexFibreCanonicalUnitCoefficient_inv_contDiffOn (i : P.frames) :
    ContDiffOn ℝ ∞ (fun z => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)
      (complexFibreLineFrameTarget C σ hSmooth O i.val) := by
  have hAn := complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i.val
  exact ((hAn.contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ).inv
    (fun z hz => complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz)

/-- The genuine compact test a/c_i; no global reciprocal regularity is asserted. -/
def complexFibreScalarFormUnitDivisionTest (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ)) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ) :=
  chartSupportedComplexCoefficientTest a
    (fun z => (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹)
    (complexFibreCanonicalUnitCoefficient_inv_contDiffOn C σ hSmooth P i)

theorem complexFibreScalarFormUnitDivisionTest_apply (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ)) (z : ℂ) :
    complexFibreScalarFormUnitDivisionTest C σ hSmooth P i a z =
      a z * (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹ := rfl

theorem complexFibreScalarFormUnitDivisionTest_tsupport (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ)) :
    tsupport (complexFibreScalarFormUnitDivisionTest C σ hSmooth P i a) ⊆ tsupport a :=
  tsupport_mul_subset_left

/-- An actual smooth chart test, before passage to any a.e. class. -/
def complexFibreScalarFormCutoffTest (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ) :=
  complexFibreFormCutoffTest C σ hSmooth O P i
    (complexFibreScalarFormUnitDivisionTest C σ hSmooth P i a)
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)

/-- Unit division recovers precisely the original scalar form coefficient. -/
theorem complexFibreScalarFormCutoffTest_apply (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) (z : ℂ) :
    complexFibreScalarFormCutoffTest C σ hSmooth P i a form z =
      a z * complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val z := by
  unfold complexFibreScalarFormCutoffTest
  rw [complexFibreFormCutoffTest_eq_mul_original,
    complexFibreScalarFormUnitDivisionTest_apply, complexFibreOriginalFormCoefficient_scalar]
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
  · rw [mul_assoc, ← mul_assoc
      ((complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z)⁻¹),
      inv_mul_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i.val z hz),
      one_mul]
  · have ha : a z = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hz (a.tsupport_subset ht))
    simp only [ha, zero_mul]

/-- A bounded coordinate on the genuine scalar-form Hilbert completion.
The support premise ensures the established original cutoff bound applies. -/
def complexFibreScalarFormL2Cutoff (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (_ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i) :
    F →L[ℂ] ChartL2 :=
  (complexFibreFormL2Cutoff C σ hSmooth O P H i
    (complexFibreScalarFormUnitDivisionTest C σ hSmooth P i a)).comp
      (V).toLinearIsometry.toContinuousLinearMap

/-- Exact smooth agreement follows from the original proved cutoff bound. -/
theorem complexFibreScalarFormL2Cutoff_ofSmooth (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i)
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha
        (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =
      chartTestL2 (complexFibreScalarFormCutoffTest C σ hSmooth P i a form) := by
  change complexFibreFormL2Cutoff C σ hSmooth O P H i
    (complexFibreScalarFormUnitDivisionTest C σ hSmooth P i a)
    (V (complexFibreSmoothScalarFormToL2 C σ hSmooth P form)) = _
  rw [complexFibreScalarUnitFormL2Equiv_ofSmooth]
  exact complexFibreFormL2Cutoff_ofSmooth C σ hSmooth O P H i _
    ((complexFibreScalarFormUnitDivisionTest_tsupport C σ hSmooth P i a).trans ha)
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth form)

/-- The representative is the literal product, measured against plane volume. -/
theorem complexFibreScalarFormL2Cutoff_ofSmooth_ae (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i)
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha
        (complexFibreSmoothScalarFormToL2 C σ hSmooth P form) =ᵐ[volume]
      fun z => a z * complexFibreOriginalScalarFormCoefficient C σ hSmooth form i.val z := by
  rw [complexFibreScalarFormL2Cutoff_ofSmooth]
  filter_upwards [coeFn_chartTestL2 (complexFibreScalarFormCutoffTest C σ hSmooth P i a form)]
    with z hz
  exact hz.trans (complexFibreScalarFormCutoffTest_apply C σ hSmooth P i a form z)

/-- The actual compact support survives completion. -/
theorem complexFibreScalarFormL2Cutoff_support (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget C σ hSmooth O i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact C σ hSmooth O P i) (form : F) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionChartCompact C σ hSmooth O P i →
      complexFibreScalarFormL2Cutoff C σ hSmooth P i a ha form z = 0 :=
  complexFibreFormL2Cutoff_support C σ hSmooth O P H i _
    ((complexFibreScalarFormUnitDivisionTest_tsupport C σ hSmooth P i a).trans ha) (V form)

end ArithCoh.Archimedean
