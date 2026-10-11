module

public import RequestProject.Archimedean.WentworthCollarRadialTrace

set_option autoImplicit false

/-! Green's formula is independent of the chosen angular seam. -/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar
open MeasureTheory Set

/-- A full angular period of the actual longitudinal flux is independent of its start. -/
theorem normalFlux_eq_shift {u : Plane → ℝ} (hu : Differentiable ℝ u)
    (T : ℝ) (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T) (t c : ℝ) :
    (∫ θ in c..c + T, fluxX u (t, θ)) = normalFlux u T t := by
  have hflux : Function.Periodic (fun θ => fluxX u (t, θ)) T :=
    (hper t).mul (dx_periodic hu T hper t)
  simpa only [zero_add, normalFlux] using hflux.intervalIntegral_add_eq c 0

/-- Actual Green formula on a full-period rectangle with arbitrary angular origin. -/
theorem periodic_collar_green_shift {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b c : ℝ) (hab : a ≤ b) :
    (∫ p in Icc (a, c) (b, c + T), energy u p + u p * laplace u p) =
      normalFlux u T b - normalFlux u T a := by
  have h := rectangle_green hu (a, c) (b, c + T) ⟨hab, by linarith⟩
  have hf : (fun x : ℝ => fluxY u (x, c + T)) = fun x => fluxY u (x, c) :=
    funext fun x => fluxY_periodic (hu.differentiable (by norm_num)) T hper x c
  change (∫ p in Icc (a, c) (b, c + T), energy u p + u p * laplace u p) =
    (((∫ x in a..b, fluxY u (x, c + T)) - ∫ x in a..b, fluxY u (x, c)) +
      ∫ θ in c..c + T, fluxX u (b, θ)) - ∫ θ in c..c + T, fluxX u (a, θ) at h
  rw [hf, sub_self, zero_add,
    normalFlux_eq_shift (hu.differentiable (by norm_num)) T hper b c,
    normalFlux_eq_shift (hu.differentiable (by norm_num)) T hper a c] at h
  exact h

end ArithCoh.Archimedean.WentworthCollar
end
