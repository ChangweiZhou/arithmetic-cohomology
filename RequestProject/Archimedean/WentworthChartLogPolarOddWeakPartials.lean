module

public import RequestProject.Archimedean.WentworthChartLogPolarWeakPartials
public import RequestProject.Archimedean.WentworthPlaneWeakReflection

set_option autoImplicit false

/-! The literal odd extension of the original closed-chart logarithmic
representative has genuine L2 weak partials on every reflection-invariant
subchart. No piecewise H1 gluing or trace premise is needed. -/
@[expose] public noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace ArithCoh.Archimedean.WentworthCollar

private theorem weak_directional_sub
    (s : Set Plane) (v : Plane) (u w X Y : Plane → ℝ)
    (hu : MemLp u 2 (volume.restrict s)) (hw : MemLp w 2 (volume.restrict s))
    (hX : MemLp X 2 (volume.restrict s)) (hY : MemLp Y 2 (volume.restrict s))
    (hx : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, X p * φ p) = -(∫ p in s, u p * fderiv ℝ φ p v))
    (hy : ∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      (∫ p in s, Y p * φ p) = -(∫ p in s, w p * fderiv ℝ φ p v))
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ)
    (hS : tsupport φ ⊆ s) :
    (∫ p in s, (X p - Y p) * φ p) =
      -(∫ p in s, (u p - w p) * fderiv ℝ φ p v) := by
  have htest : MemLp φ 2 (volume.restrict s) :=
    (hφ.continuous.memLp_of_hasCompactSupport hC).restrict s
  have hdt : MemLp (fun p => fderiv ℝ φ p v) 2 (volume.restrict s) :=
    (((contDiff_infty_iff_fderiv.mp hφ).2.continuous.clm_apply continuous_const).memLp_of_hasCompactSupport
      (hC.fderiv_apply ℝ v)).restrict s
  simp_rw [sub_mul]
  rw [integral_sub (f := fun p => X p * φ p) (g := fun p => Y p * φ p)
      (hX.integrable_mul htest) (hY.integrable_mul htest),
    integral_sub (f := fun p => u p * fderiv ℝ φ p v)
      (g := fun p => w p * fderiv ℝ φ p v)
      (hu.integrable_mul hdt) (hw.integrable_mul hdt),
    hx φ hφ hC hS, hy φ hφ hC hS]
  ring

/-- The original closed graph produces the actual odd logarithmic scalar
and both of its weak partials. The geometric symmetry is an equality of the
literal coordinate set; the weak identities are conclusions. -/
theorem chartDbarClosedGraph_logPullback_odd_exists_weak_partials
    {p : ChartL2 × ChartL2} (hp : p ∈ chartDbarClosedGraph)
    (s : Set Plane) (hs : MeasurableSet s) (hstrip : s ⊆ logPolarStrip)
    (a : ℝ) (ha : ∀ q ∈ s, a ≤ q.1) (b : ℝ)
    (hR : radialReflect b ⁻¹' s = s) :
    ∃ X Y : Plane → ℝ,
      MemLp (radialOddTest b (logPullback (chartPlaneReal p.1))) 2 (volume.restrict s) ∧
      MemLp X 2 (volume.restrict s) ∧ MemLp Y 2 (volume.restrict s) ∧
      (∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∫ q in s, X q * φ q) =
          -(∫ q in s, radialOddTest b (logPullback (chartPlaneReal p.1)) q * dx φ q)) ∧
      (∀ (φ : Plane → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
        (∫ q in s, Y q * φ q) =
          -(∫ q in s, radialOddTest b (logPullback (chartPlaneReal p.1)) q * dy φ q)) := by
  obtain ⟨GX, GY, hx, hy⟩ :=
    chartDbarClosedGraph_logPullback_exists_weak_partials hp s hs hstrip a ha
  let u := logPullback (chartPlaneReal p.1)
  have hu : MemLp u 2 (volume.restrict s) :=
    logPullback_memLp_on_strip (chartPlaneReal_memLp p.1) s hs hstrip a ha
  have hUR : MemLp (fun q => u (radialReflect b q)) 2 (volume.restrict s) :=
    hu.comp_measurePreserving (radialReflect_restrict_measurePreserving b s hR)
  have hXR : MemLp (fun q => -GX (radialReflect b q)) 2 (volume.restrict s) :=
    ((Lp.memLp GX).comp_measurePreserving
      (radialReflect_restrict_measurePreserving b s hR)).neg
  have hYR : MemLp (fun q => GY (radialReflect b q)) 2 (volume.restrict s) :=
    (Lp.memLp GY).comp_measurePreserving (radialReflect_restrict_measurePreserving b s hR)
  refine ⟨(fun q => GX q - (-GX (radialReflect b q))),
    (fun q => GY q - GY (radialReflect b q)), hu.sub hUR,
    (Lp.memLp GX).sub hXR, (Lp.memLp GY).sub hYR, ?_, ?_⟩
  · exact weak_directional_sub s (1, 0) u (fun q => u (radialReflect b q))
      GX (fun q => -GX (radialReflect b q)) hu hUR (Lp.memLp GX) hXR hx
      (planeWeak_dx_radialReflect b s hR u GX hx)
  · exact weak_directional_sub s (0, 1) u (fun q => u (radialReflect b q))
      GY (fun q => GY (radialReflect b q)) hu hUR (Lp.memLp GY) hYR hy
      (planeWeak_dy_radialReflect b s hR u GY hy)

end ArithCoh.Archimedean.WentworthCollar
end
