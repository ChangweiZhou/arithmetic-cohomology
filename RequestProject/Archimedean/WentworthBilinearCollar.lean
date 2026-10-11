module

public import RequestProject.Archimedean.WentworthBilinearRectangle
public import RequestProject.Archimedean.WentworthCollarRadialTrace

set_option autoImplicit false

/-! Bilinear periodic-collar Green identity with the actual mixed normal flux. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- The original angular integral of the first field times the normal derivative of the second. -/
def mixedNormalFlux (u v : Plane → ℝ) (T t : ℝ) : ℝ :=
  ∫ θ in 0..T, mixedFluxX u v (t, θ)

theorem mixedNormalFlux_eq_shift {u v : Plane → ℝ} (hv : Differentiable ℝ v)
    (T : ℝ) (huP : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (hvP : ∀ x, Function.Periodic (fun θ => v (x, θ)) T) (t c : ℝ) :
    (∫ θ in c..c + T, mixedFluxX u v (t, θ)) = mixedNormalFlux u v T t := by
  have hf : Function.Periodic (fun θ => mixedFluxX u v (t, θ)) T :=
    (huP t).mul (dx_periodic hv T hvP t)
  simpa only [zero_add, mixedNormalFlux] using hf.intervalIntegral_add_eq c 0

/-- The mixed boundary Green formula follows from original periodic fields,
with no boundary identity or symmetry assumed. -/
theorem periodic_bilinear_green_shift {u v : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (T : ℝ) (hT : 0 ≤ T)
    (huP : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (hvP : ∀ x, Function.Periodic (fun θ => v (x, θ)) T)
    (a b c : ℝ) (hab : a ≤ b) :
    (∫ p in Icc (a, c) (b, c + T), mixedEnergy u v p + u p * laplace v p) =
      mixedNormalFlux u v T b - mixedNormalFlux u v T a := by
  have h := rectangle_bilinear_green hu hv (a, c) (b, c + T) ⟨hab, by linarith⟩
  have hf : (fun x : ℝ => mixedFluxY u v (x, c + T)) = fun x => mixedFluxY u v (x, c) := by
    funext x
    change u (x, c + T) * dy v (x, c + T) = u (x, c) * dy v (x, c)
    have h0 : u (x, c + T) = u (x, c) := huP x c
    have h1 : dy v (x, c + T) = dy v (x, c) :=
      dy_periodic (hv.differentiable (by norm_num)) T hvP x c
    rw [h0, h1]
  change (∫ p in Icc (a, c) (b, c + T), mixedEnergy u v p + u p * laplace v p) =
    (((∫ x in a..b, mixedFluxY u v (x, c + T)) - ∫ x in a..b, mixedFluxY u v (x, c)) +
      ∫ θ in c..c + T, mixedFluxX u v (b, θ)) - ∫ θ in c..c + T, mixedFluxX u v (a, θ) at h
  rw [hf, sub_self, zero_add,
    mixedNormalFlux_eq_shift (hv.differentiable (by norm_num)) T huP hvP b c,
    mixedNormalFlux_eq_shift (hv.differentiable (by norm_num)) T huP hvP a c] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar
end
