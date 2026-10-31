module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Global Bochner integration is the original weighted chart sum

For every continuous complex-valued function on the actual compact curve, the
finite Borel measure constructed from arbitrary genuine `P` and `A` has exactly
the finite partition-weighted plane integral. Both global and chart-pushforward
integrability are proved from compactness and the established finite masses.
No completed scalar/line L2 equivalence or canonical area identification is an
input or a conclusion of this module.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalAreaIntegralPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance globalAreaIntegralPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)

local instance globalAreaIntegralPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

theorem complexFibreGlobalAreaMeasure_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F) :
    Integrable F (complexFibreGlobalAreaMeasure C σ hSmooth L P A) := by
  letI := complexRationalPoint_compactSpace C σ
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth L P A
  exact hF.integrable_of_hasCompactSupport (isClosed_tsupport F).isCompact

theorem complexFibreChartAreaPushforward_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) (i : P.frames)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F) :
    Integrable F (Measure.map (complexFibreLineFrameChart C σ hSmooth L i.val).symm
      (complexFibreChartAreaMeasure C σ hSmooth L P A i)) := by
  letI := complexRationalPoint_compactSpace C σ
  letI := complexFibreChartAreaMeasure_isFiniteMeasure C σ hSmooth L P A i
  exact hF.integrable_of_hasCompactSupport (isClosed_tsupport F).isCompact

/-- The literal global complex integral agrees with the original supported
finite chart sum, without an assumed compatibility witness. -/
theorem complexFibreGlobalAreaMeasure_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F) :
    (∫ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z * A.weight i.val z) •
          F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  classical
  rw [complexFibreGlobalAreaMeasure, integral_finset_sum_measure
    (fun i _ => complexFibreChartAreaPushforward_integrable C σ hSmooth L P A i F hF)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_map (complexFibreChartAreaInverse_aemeasurable C σ hSmooth L P A i)
    hF.aestronglyMeasurable]
  rw [complexFibreChartAreaMeasure, integral_withDensity_eq_integral_toReal_smul
    (complexFibreSupportedAreaDensity_continuous C σ hSmooth L P A i).measurable.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp_rw [ENNReal.toReal_ofReal (complexFibreSupportedAreaDensity_nonneg C σ hSmooth L P A i _)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  change complexFibreSupportedAreaDensity C σ hSmooth L P A i z •
    F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) = 0
  rw [complexFibreSupportedAreaDensity_eq_zero C σ hSmooth L P A i hz, zero_smul]

/-- A multiplication-form version for comparison with Hermitian chart
pairings. The area and partition factors retain their original real values. -/
theorem complexFibreGlobalAreaMeasure_integral_complex
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (F : ComplexRationalPoint C σ → ℂ) (hF : Continuous F) :
    (∫ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A) =
      ∑ i : P.frames, ∫ z : ℂ,
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) *
          (A.weight i.val z : ℂ) *
          F ((complexFibreLineFrameChart C σ hSmooth L i.val).symm z) := by
  simpa only [Complex.real_smul, Complex.ofReal_mul] using
    complexFibreGlobalAreaMeasure_integral C σ hSmooth L P A F hF

end ArithCoh.Archimedean
