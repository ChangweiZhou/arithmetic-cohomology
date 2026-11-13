module

public import RequestProject.Archimedean.ChartCompactJacobianL2Transport
public import RequestProject.Archimedean.ComplexFibrePartitionErrorBound

/-!
# Actual compact-overlap L2 transport for the original partition error

The original charts, intersection of partition supports, frame transition,
and Wirtinger derivative of the original partition weight determine this
bounded operator. Its bound is derived from the already proved compact
numerator and strictly positive Jacobian bounds. The literal a.e. formula
agrees with each original smooth receiving-component transport.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complexFibrePartitionErrorL2TransportPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

/-- The actual overlap Jacobian measure, on the source chart plane. -/
def complexFibrePartitionOverlapJacobianMeasure (i j : P.frames) : Measure ℂ :=
  chartCompactJacobianMeasure
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val))
    (complexFibrePartitionOverlapCompact C σ hSmooth L P i j)

/-- Its pushforward is exactly Lebesgue measure restricted to the receiving
compact, rather than an assumed comparison of chart representatives. -/
theorem complexFibrePartitionOverlapJacobianMeasure_map (i j : P.frames) :
    Measure.map
      ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val))
      (complexFibrePartitionOverlapJacobianMeasure C σ hSmooth L P i j) =
      volume.restrict (complexFibrePartitionOverlapCompact C σ hSmooth L P j i) := by
  rw [complexFibrePartitionOverlapJacobianMeasure,
    chartCompactJacobianMeasure_map _ _
      (complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j)
      (complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j)
      (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val),
    complexFibrePartitionOverlapCompact_transition_image C σ hSmooth L P i j]

/-- The ratio bound follows from the original compact overlap estimates. -/
theorem exists_complexFibrePartitionErrorL2Transport_bound (i j : P.frames) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z ∈ complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖complexFibrePartitionErrorMultiplier C σ hSmooth L P i j z‖ ^ 2 ≤
          B * Complex.normSq (deriv
            ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j.val)) z) := by
  obtain ⟨A, hA, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibrePartitionOverlap_transport_constants C σ hSmooth L P i j
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  intro z hz
  calc
    _ ≤ A := hupper z hz
    _ = (A / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlower z hz) (div_nonneg hA hδ.le)

def complexFibrePartitionErrorL2TransportBound (i j : P.frames) : ℝ :=
  (exists_complexFibrePartitionErrorL2Transport_bound C σ hSmooth L P i j).choose

theorem complexFibrePartitionErrorL2TransportBound_nonneg (i j : P.frames) :
    0 ≤ complexFibrePartitionErrorL2TransportBound C σ hSmooth L P i j :=
  (exists_complexFibrePartitionErrorL2Transport_bound C σ hSmooth L P i j).choose_spec.1

theorem complexFibrePartitionErrorL2TransportBound_spec (i j : P.frames) :
    ∀ z ∈ complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
      ‖complexFibrePartitionErrorMultiplier C σ hSmooth L P i j z‖ ^ 2 ≤
        complexFibrePartitionErrorL2TransportBound C σ hSmooth L P i j *
          Complex.normSq (deriv
            ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
              (complexFibreLineFrameChart C σ hSmooth L j.val)) z) :=
  (exists_complexFibrePartitionErrorL2Transport_bound C σ hSmooth L P i j).choose_spec.2

/-- Literal bounded receiving-component transport between ordinary plane L2
spaces, using the actual overlap and its actual Jacobian. -/
def complexFibrePartitionErrorL2Transport (i j : P.frames) : ChartL2 →L[ℂ] ChartL2 :=
  chartCompactJacobianL2Transport
    ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j.val))
    (complexFibrePartitionOverlapCompact C σ hSmooth L P i j)
    (complexFibrePartitionErrorMultiplier C σ hSmooth L P i j)
    (complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j)
    (complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j)
    (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val)
    (complexFibrePartitionErrorMultiplier_continuousOn C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound_nonneg C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound_spec C σ hSmooth L P i j)

/-- Literal a.e. formula for any chosen representative of a receiving L2 class. -/
theorem complexFibrePartitionErrorL2Transport_ae_of_ae
    (i j : P.frames) (q : ChartL2) (g : ℂ → ℂ) (hq : q =ᵐ[volume] g) :
    complexFibrePartitionErrorL2Transport C σ hSmooth L P i j q =ᵐ[volume]
      fun z => (complexFibrePartitionOverlapCompact C σ hSmooth L P i j).indicator
        (complexFibrePartitionErrorMultiplier C σ hSmooth L P i j) z *
        g (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) z) :=
  chartCompactJacobianL2Transport_ae_of_ae _ _ _
    (complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j)
    (complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j)
    (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val)
    (complexFibrePartitionErrorMultiplier_continuousOn C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound_nonneg C σ hSmooth L P i j)
    (complexFibrePartitionErrorL2TransportBound_spec C σ hSmooth L P i j) q g hq

theorem complexFibrePartitionErrorL2Transport_ae (i j : P.frames) (q : ChartL2) :
    complexFibrePartitionErrorL2Transport C σ hSmooth L P i j q =ᵐ[volume]
      fun z => (complexFibrePartitionOverlapCompact C σ hSmooth L P i j).indicator
        (complexFibrePartitionErrorMultiplier C σ hSmooth L P i j) z *
        q (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) z) :=
  complexFibrePartitionErrorL2Transport_ae_of_ae C σ hSmooth L P i j q q
    (Eventually.of_forall (fun _ => rfl))

theorem complexFibrePartitionErrorL2Transport_support (i j : P.frames) (q : ChartL2) :
    ∀ᵐ z ∂volume, z ∉ complexFibrePartitionOverlapCompact C σ hSmooth L P i j →
      complexFibrePartitionErrorL2Transport C σ hSmooth L P i j q z = 0 := by
  classical
  filter_upwards [complexFibrePartitionErrorL2Transport_ae C σ hSmooth L P i j q]
    with z hz
  intro hzero
  rw [hz, indicator_of_notMem hzero, zero_mul]

/-- Each smooth receiving component is sent to the exact original transport
summand, including the zero extension off its genuine compact overlap. -/
theorem complexFibrePartitionErrorL2Transport_ofSmooth_ae
    (i j : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibrePartitionErrorL2Transport C σ hSmooth L P i j
      (complexFibreFiniteL2Coordinates C σ hSmooth L P f j) =ᵐ[volume]
      complexFibrePartitionErrorTransport C σ hSmooth L P i j f := by
  classical
  have h := complexFibrePartitionErrorL2Transport_ae_of_ae C σ hSmooth L P i j
    (complexFibreFiniteL2Coordinates C σ hSmooth L P f j)
    (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)
    (coeFn_chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j f))
  filter_upwards [h] with z hz
  rw [hz]
  by_cases hmem : z ∈ complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  · simp only [indicator_of_mem hmem, complexFibrePartitionErrorTransport]
  · rw [indicator_of_notMem hmem, zero_mul,
      complexFibrePartitionErrorTransport_eq_zero_off C σ hSmooth L P i j f hmem]

end ArithCoh.Archimedean
