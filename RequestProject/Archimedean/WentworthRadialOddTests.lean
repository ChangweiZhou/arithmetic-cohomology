module

public import RequestProject.Archimedean.WentworthHarmonicRadialReflection
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

set_option autoImplicit false

/-!
Actual test functions for weak reflection at a logarithmic circle.
Antisymmetrizing a compact smooth planar test gives a compact smooth test
which vanishes on the reflection line. Its uniform linear vanishing bound
is derived from its actual derivatives via the compact-support Lipschitz
theorem. This is the cancellation required to cut the test off at distance
ε from the boundary without an unbounded ε⁻¹ error. No weak reflection or
boundary regularity theorem is assumed or claimed here.
-/

@[expose] public noncomputable section
open Set
open scoped ContDiff
namespace ArithCoh.Archimedean.WentworthCollar

/-- The literal reflection in the logarithmic radial coordinate. -/
def radialReflectionHomeomorph (b : ℝ) : Plane ≃ₜ Plane where
  toFun := radialReflect b
  invFun := radialReflect b
  left_inv := by
    rintro ⟨t, θ⟩
    change (2 * b - (2 * b - t), θ) = (t, θ)
    congr 1 <;> ring
  right_inv := by
    rintro ⟨t, θ⟩
    change (2 * b - (2 * b - t), θ) = (t, θ)
    congr 1 <;> ring
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

/-- Antisymmetrization of the actual test, without dividing by distance. -/
def radialOddTest (b : ℝ) (φ : Plane → ℝ) (p : Plane) : ℝ :=
  φ p - φ (radialReflect b p)

theorem radialOddTest_contDiff (b : ℝ) {φ : Plane → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (radialOddTest b φ) := by
  apply hφ.sub
  exact hφ.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)

theorem radialOddTest_hasCompactSupport (b : ℝ) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (radialOddTest b φ) :=
  hφ.sub (hφ.comp_homeomorph (radialReflectionHomeomorph b))

@[simp] theorem radialOddTest_boundary (b θ : ℝ) (φ : Plane → ℝ) :
    radialOddTest b φ (b, θ) = 0 := by
  simp [radialOddTest, radialReflect, show 2 * b - b = b by ring]

theorem radialOddTest_reflect (b : ℝ) (φ : Plane → ℝ) (p : Plane) :
    radialOddTest b φ (radialReflect b p) = -radialOddTest b φ p := by
  have hR := (radialReflectionHomeomorph b).left_inv p
  change radialReflect b (radialReflect b p) = p at hR
  simp only [radialOddTest, hR]
  ring

/-- Exact distance to the reflected point in the project's planar norm. -/
theorem norm_sub_radialReflect (b t θ : ℝ) :
    ‖(t, θ) - radialReflect b (t, θ)‖ = 2 * |t - b| := by
  change max ‖t - (2 * b - t)‖ ‖θ - θ‖ = 2 * |t - b|
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  rw [show t - (2 * b - t) = 2 * (t - b) by ring, abs_mul]
  norm_num

/-- A compact smooth test has an actual UNIFORM first-order vanishing
bound at the reflection line. This is the estimate used in the thin-strip
cutoff construction for zero-Dirichlet weak reflection. -/
theorem radialOddTest_exists_boundary_bound (b : ℝ) {φ : Plane → ℝ}
    (hφ : HasCompactSupport φ) (hSmooth : ContDiff ℝ ∞ φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t θ : ℝ,
      ‖radialOddTest b φ (t, θ)‖ ≤ M * |t - b| := by
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    hφ hSmooth (by simp)
  refine ⟨2 * (L : ℝ), by positivity, ?_⟩
  intro t θ
  calc
    ‖radialOddTest b φ (t, θ)‖ ≤
        (L : ℝ) * ‖(t, θ) - radialReflect b (t, θ)‖ :=
      hL.norm_sub_le (t, θ) (radialReflect b (t, θ))
    _ = (2 * (L : ℝ)) * |t - b| := by
      rw [norm_sub_radialReflect]
      ring

end ArithCoh.Archimedean.WentworthCollar
end
