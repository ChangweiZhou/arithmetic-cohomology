module

public import RequestProject.Archimedean.WentworthCollarGreenRectangle

set_option autoImplicit false

/-!
# Flat periodic collar Green identity from actual boundary calculus

For a genuine smooth real function on a flat cylinder, periodicity cancels
the angular seam in Green's formula. If its actual coordinate Laplacian
vanishes, the difference of end fluxes equals the nonnegative bulk Dirichlet
energy. This supplies a boundary Green producer, not an assumed Green-positive
operator. It does not yet construct the compact exterior component of a
punctured Riemann surface or its Sobolev Dirichlet-to-Neumann map.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open MeasureTheory Set

/-- Actual angular boundary pairing, with unnormalized dθ as in Wentworth. -/
def normalFlux (u : Plane → ℝ) (T t : ℝ) : ℝ :=
  ∫ θ in 0..T, fluxX u (t, θ)

/-- The angular seam cancels because the function and its actual derivative
are periodic; derivative periodicity is derived, not an extra assumption. -/
theorem periodic_collar_green {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ p in Icc (a, 0) (b, T), energy u p + u p * laplace u p) =
      normalFlux u T b - normalFlux u T a := by
  have h := rectangle_green hu (a, 0) (b, T) ⟨hab, hT⟩
  have hy : ∀ x : ℝ, fluxY u (x, T) = fluxY u (x, 0) := by
    intro x
    simpa only [zero_add] using
      (fluxY_periodic (hu.differentiable (by norm_num)) T hper x 0)
  have hf : (fun x : ℝ => fluxY u (x, T)) = fun x => fluxY u (x, 0) := funext hy
  change (∫ p in Icc (a, 0) (b, T), energy u p + u p * laplace u p) =
    (((∫ x in a..b, fluxY u (x, T)) - ∫ x in a..b, fluxY u (x, 0)) +
      normalFlux u T b) - normalFlux u T a at h
  rw [hf, sub_self, zero_add] at h
  exact h

/-- The boundary-flux difference is the actual nonnegative bulk energy of a
harmonic function, with outward signs at the two ends of the cylinder. -/
theorem harmonic_collar_energy {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, T), laplace u p = 0) :
    normalFlux u T b - normalFlux u T a =
      ∫ p in Icc (a, 0) (b, T), energy u p := by
  rw [← periodic_collar_green hu T hT hper a b hab]
  apply setIntegral_congr_fun measurableSet_Icc
  intro p hp
  change energy u p + u p * laplace u p = energy u p
  rw [hharm p hp, mul_zero, add_zero]

/-- Monotonicity of the actual end flux follows from a positive bulk integral. -/
theorem harmonic_collar_flux_mono {u : Plane → ℝ} (hu : ContDiff ℝ 2 u)
    (T : ℝ) (hT : 0 ≤ T)
    (hper : ∀ x, Function.Periodic (fun θ => u (x, θ)) T)
    (a b : ℝ) (hab : a ≤ b)
    (hharm : ∀ p ∈ Icc (a, 0) (b, T), laplace u p = 0) :
    normalFlux u T a ≤ normalFlux u T b := by
  have h := harmonic_collar_energy hu T hT hper a b hab hharm
  have hnonneg : 0 ≤ ∫ p in Icc (a, 0) (b, T), energy u p :=
    setIntegral_nonneg measurableSet_Icc fun p _ => energy_nonneg u p
  linarith

end ArithCoh.Archimedean.WentworthCollar

end
