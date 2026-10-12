module

public import RequestProject.Archimedean.ComplexFibrePartitionErrorL2Transport
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarLocalization

/-!
# Finite transport formula for the original completed partition error

The bounded literal overlap maps recover the original smooth partition error.
Density in the original finite coefficient carrier identifies their finite sum
with the already constructed error extension. The resulting identity holds
on the actual original integrated line completion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology Distributions

namespace ArithCoh.Archimedean

/-- A finite sum of actual L2 classes has the sum of any a.e. representatives. -/
theorem chartL2_finset_sum_representatives {ι : Type*} (s : Finset ι)
    (q : ι → ChartL2) (g : ι → ℂ → ℂ)
    (h : ∀ j ∈ s, q j =ᵐ[volume] g j) :
    (∑ j ∈ s, q j : ChartL2) =ᵐ[volume] fun z => ∑ j ∈ s, g j z := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simpa only [Finset.sum_empty, Pi.zero_apply] using Lp.coeFn_zero ℂ 2 (volume : Measure ℂ)
  | @insert a s ha ih =>
    intro h
    have hs := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (q a) (∑ j ∈ s, q j),
      h a (Finset.mem_insert_self a s), hs] with z hadd haeq hseq
    simp only [Pi.add_apply] at hadd
    rw [hadd, haeq, hseq]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complexFibreCompletedPartitionErrorTransportPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The literal finite sum of the receiving-component transport operators. -/
def complexFibrePartitionErrorL2Sum (i : P.frames) :
    (P.frames → ChartL2) →L[ℂ] ChartL2 :=
  ∑ j : P.frames, (complexFibrePartitionErrorL2Transport C σ hSmooth L P i j).comp
    (ContinuousLinearMap.proj j)

theorem complexFibrePartitionErrorL2Sum_apply (i : P.frames) (q : P.frames → ChartL2) :
    complexFibrePartitionErrorL2Sum C σ hSmooth L P i q =
      ∑ j : P.frames, complexFibrePartitionErrorL2Transport C σ hSmooth L P i j (q j) := by
  classical
  simp only [complexFibrePartitionErrorL2Sum, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- Exact agreement on the literal original smooth coefficient map. -/
theorem complexFibrePartitionErrorL2Sum_ofSmooth (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibrePartitionErrorL2Sum C σ hSmooth L P i
      (complexFibreFiniteL2Coordinates C σ hSmooth L P f) =
      chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f) := by
  classical
  rw [complexFibrePartitionErrorL2Sum_apply]
  apply Lp.ext
  filter_upwards [chartL2_finset_sum_representatives Finset.univ
      (fun j => complexFibrePartitionErrorL2Transport C σ hSmooth L P i j
        (complexFibreFiniteL2Coordinates C σ hSmooth L P f j))
      (fun j => complexFibrePartitionErrorTransport C σ hSmooth L P i j f)
      (fun j _ => complexFibrePartitionErrorL2Transport_ofSmooth_ae C σ hSmooth L P i j f),
    coeFn_chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f)]
    with z hsum herr
  rw [hsum, herr]
  exact (complexFibrePartitionDbarErrorTest_eq_sum_transport C σ hSmooth L P i f z).symm

/-- Smooth density identifies the actual original bounded extension, on its
original finite carrier, with the independently constructed literal sum. -/
theorem complexFibreFinitePartitionErrorExtension_eq_transportSum (i : P.frames)
    (q : complexFibreFiniteL2Carrier C σ hSmooth L P) :
    complexFibreFinitePartitionErrorExtension C σ hSmooth L P q i =
      complexFibrePartitionErrorL2Sum C σ hSmooth L P i q.val := by
  apply (complexFibreFiniteL2ToCarrier_denseRange C σ hSmooth L P).induction_on
    (p := fun q => complexFibreFinitePartitionErrorExtension C σ hSmooth L P q i =
      complexFibrePartitionErrorL2Sum C σ hSmooth L P i q.val) q
  · exact isClosed_eq
      ((continuous_apply i).comp
        (complexFibreFinitePartitionErrorExtension C σ hSmooth L P).continuous)
      ((complexFibrePartitionErrorL2Sum C σ hSmooth L P i).continuous.comp
        continuous_subtype_val)
  · intro f
    rw [complexFibreFinitePartitionErrorExtension_coe]
    change chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f) =
      complexFibrePartitionErrorL2Sum C σ hSmooth L P i
        (complexFibreFiniteL2Coordinates C σ hSmooth L P f)
    exact (complexFibrePartitionErrorL2Sum_ofSmooth C σ hSmooth L P i f).symm

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The same identification on the actual original integrated completion. -/
theorem complexFibreLineL2DbarError_eq_transportSum (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreLineL2DbarError C σ hSmooth L P A H i f =
      complexFibrePartitionErrorL2Sum C σ hSmooth L P i
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f) := by
  change complexFibreFinitePartitionErrorExtension C σ hSmooth L P
    (complexFibreIntegratedFiniteEquivalence C σ hSmooth L P A H f) i = _
  rw [complexFibreFinitePartitionErrorExtension_eq_transportSum,
    complexFibreIntegratedFiniteEquivalence_coordinates]

theorem complexFibreLineL2DbarError_eq_sum_transport (i : P.frames)
    (f : ComplexFibreLineL2 C σ hSmooth L P A H) :
    complexFibreLineL2DbarError C σ hSmooth L P A H i f =
      ∑ j : P.frames, complexFibrePartitionErrorL2Transport C σ hSmooth L P i j
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f j) := by
  rw [complexFibreLineL2DbarError_eq_transportSum, complexFibrePartitionErrorL2Sum_apply]

end ArithCoh.Archimedean
