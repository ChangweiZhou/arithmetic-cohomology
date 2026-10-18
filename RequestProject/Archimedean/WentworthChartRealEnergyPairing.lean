module

public import RequestProject.Archimedean.ChartDbarClosedPairing
public import RequestProject.Archimedean.WentworthChartWeakRealPart

set_option autoImplicit false

/-! The original closed chart energy has the literal real weak-gradient
pairing against every actual compact plane test. The factor four and all
real-part/volume identifications are proved from the original graph. -/
@[expose] public noncomputable section
open TopologicalSpace MeasureTheory
open scoped Distributions ContDiff
namespace ArithCoh.Archimedean.WentworthCollar

/-- The real-plane weak gradients produced from the original chart graph
also compute its energy pairing against the genuine smooth test lift. -/
theorem chartDbarClosedGraph_exists_real_plane_energy_pairing
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph) :
    ∃ X Y : Plane → ℝ,
      MemLp X 2 (volume : Measure Plane) ∧ MemLp Y 2 (volume : Measure Plane) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, X q * φ q) = -(∫ q, chartPlaneReal p.1 q * dx φ q)) ∧
      (∀ (φ : Plane → ℝ), HasCompactSupport φ → ContDiff ℝ ∞ φ →
        (∫ q, Y q * φ q) = -(∫ q, chartPlaneReal p.1 q * dy φ q)) ∧
      (∀ (φ : Plane → ℝ) (hC : HasCompactSupport φ) (hφ : ContDiff ℝ ∞ φ),
        4 * (inner ℂ p.2 (chartTestL2 (chartDbar ⊤ (planeChartTest hC hφ)))).re =
          (∫ q, X q * dx φ q) + (∫ q, Y q * dy φ q)) := by
  obtain ⟨gx, gy, hxWeak, hyWeak, hpair, _⟩ :=
    chartDbarClosedGraph_exists_weak_directionals_pairing hp
  refine ⟨chartPlaneReal gx, chartPlaneReal gy,
    chartPlaneReal_memLp gx, chartPlaneReal_memLp gy, ?_, ?_, ?_⟩
  · intro φ hC hφ
    have h := congrArg Complex.re (hxWeak (planeChartTest hC hφ))
    simp only [Complex.neg_re] at h
    rw [chartTestL2_inner_re_plane gx (planeChartTest hC hφ) φ (fun _ => rfl),
      chartTestL2_inner_re_plane p.1
        (chartDirectional ⊤ 1 (planeChartTest hC hφ)) (dx φ)
        (planeChartTest_directional_one hC hφ)] at h
    exact h
  · intro φ hC hφ
    have h := congrArg Complex.re (hyWeak (planeChartTest hC hφ))
    simp only [Complex.neg_re] at h
    rw [chartTestL2_inner_re_plane gy (planeChartTest hC hφ) φ (fun _ => rfl),
      chartTestL2_inner_re_plane p.1
        (chartDirectional ⊤ Complex.I (planeChartTest hC hφ)) (dy φ)
        (planeChartTest_directional_I hC hφ)] at h
    exact h
  · intro φ hC hφ
    have h := congrArg Complex.re (hpair (planeChartTest hC hφ))
    have hx := chartTestL2_inner_re_plane gx
      (chartDirectional ⊤ 1 (planeChartTest hC hφ)) (dx φ)
      (planeChartTest_directional_one hC hφ)
    have hy := chartTestL2_inner_re_plane gy
      (chartDirectional ⊤ Complex.I (planeChartTest hC hφ)) (dy φ)
      (planeChartTest_directional_I hC hφ)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.add_re] at h
    exact h.trans (congrArg₂ (· + ·) hx hy)

end ArithCoh.Archimedean.WentworthCollar
end
