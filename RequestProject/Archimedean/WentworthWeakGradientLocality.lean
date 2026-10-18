module

public import RequestProject.Archimedean.WentworthChartWeakRealPart
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

set_option autoImplicit false

/-! An actual weak gradient vanishes wherever the original function vanishes
on an open set. This derives the interior-zero derivative condition needed
for reflection from the genuine disk constraint, rather than assuming it. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory Set
open scoped Distributions ContDiff
namespace ArithCoh.Archimedean.WentworthCollar

/-- Locality of a genuine weak directional derivative, proved by compact
smooth tests and the fundamental lemma for locally integrable functions. -/
theorem planeWeakDirectional_zero_on_open
    (u g : Plane → ℝ) (v : Plane) (hg : LocallyIntegrable g volume)
    (hweak : ∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
      (∫ q, g q * φ q) = -(∫ q, u q * fderiv ℝ φ q v))
    {U : Set Plane} (hU : IsOpen U)
    (hu : ∀ᵐ q ∂volume, q ∈ U → u q = 0) :
    ∀ᵐ q ∂volume, q ∈ U → g q = 0 := by
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg.locallyIntegrableOn U)
  intro φ hφ hC hsupport
  have hz : (∫ q, u q * fderiv ℝ φ q v) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with q hq
    by_cases hqU : q ∈ U
    · simp [hq hqU]
    · have hnot : q ∉ tsupport φ := fun h => hqU (hsupport h)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp
  have h := hweak φ hC hφ
  rw [hz, neg_zero] at h
  simpa only [smul_eq_mul, mul_comm] using h

/-- For the original closed chart graph, zero of its real scalar on an open
set forces both produced real weak partials to vanish there almost everywhere. -/
theorem chartDbarClosedGraph_exists_real_plane_weak_partials_zero_on_open
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph)
    {U : Set Plane} (hU : IsOpen U)
    (hu : ∀ᵐ q ∂volume, q ∈ U → chartPlaneReal p.1 q = 0) :
    ∃ X Y : Plane → ℝ,
      MemLp X 2 (volume : Measure Plane) ∧ MemLp Y 2 (volume : Measure Plane) ∧
      (∀ᵐ q ∂volume, q ∈ U → X q = 0) ∧
      (∀ᵐ q ∂volume, q ∈ U → Y q = 0) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, X q * φ q) = -(∫ q, chartPlaneReal p.1 q * dx φ q)) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, Y q * φ q) = -(∫ q, chartPlaneReal p.1 q * dy φ q)) := by
  obtain ⟨X, Y, hX, hY, hx, hy⟩ :=
    chartDbarClosedGraph_exists_real_plane_weak_partials hp
  refine ⟨X, Y, hX, hY, ?_, ?_, hx, hy⟩
  · exact planeWeakDirectional_zero_on_open (chartPlaneReal p.1) X (1, 0)
      (hX.locallyIntegrable (by norm_num)) hx hU hu
  · exact planeWeakDirectional_zero_on_open (chartPlaneReal p.1) Y (0, 1)
      (hY.locallyIntegrable (by norm_num)) hy hU hu

end ArithCoh.Archimedean.WentworthCollar
end
