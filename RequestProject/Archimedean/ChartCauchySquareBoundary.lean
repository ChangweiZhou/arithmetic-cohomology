module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The Cauchy kernel on the boundary of a square

`squareBoundaryIntegral` is the positively oriented four-interval boundary
expression used by Mathlib's rectangle version of Green's theorem.  In
particular it is an actual integral, rather than an axiomatic contour operation.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Set Filter
open scoped Topology

namespace ArithCoh.Archimedean

/-- The counterclockwise boundary integral around `[-r,r] × [-r,r]`. -/
def squareBoundaryIntegral (r : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in -r..r, f (x + (-r : ℝ) * I)) -
    (∫ x : ℝ in -r..r, f (x + r * I)) +
    I * (∫ y : ℝ in -r..r, f (r + y * I)) -
    I * (∫ y : ℝ in -r..r, f ((-r : ℝ) + y * I))

/-- The four edge integrability conditions. -/
def SquareBoundaryIntegrable (r : ℝ) (f : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + (-r : ℝ) * I)) volume (-r) r ∧
  IntervalIntegrable (fun x : ℝ => f (x + r * I)) volume (-r) r ∧
  IntervalIntegrable (fun y : ℝ => f (r + y * I)) volume (-r) r ∧
  IntervalIntegrable (fun y : ℝ => f ((-r : ℝ) + y * I)) volume (-r) r

private theorem horizontal_ne_zero {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    (x : ℂ) + r * I ≠ 0 := by
  intro h
  exact hr (by simpa using congrArg Complex.im h)

private theorem vertical_ne_zero {r : ℝ} (hr : r ≠ 0) (x : ℝ) :
    (r : ℂ) + x * I ≠ 0 := by
  intro h
  exact hr (by simpa using congrArg Complex.re h)

/-- The inverse kernel is integrable along every edge of a nondegenerate square. -/
theorem squareBoundaryIntegrable_inv {r : ℝ} (hr : r ≠ 0) :
    SquareBoundaryIntegrable r (fun z => z⁻¹) := by
  have hh (s : ℝ) (hs : s ≠ 0) :
      Continuous (fun x : ℝ => ((x : ℂ) + s * I)⁻¹) :=
    (by fun_prop : Continuous (fun x : ℝ => (x : ℂ) + s * I)).inv₀
      (horizontal_ne_zero hs)
  have hv (s : ℝ) (hs : s ≠ 0) :
      Continuous (fun x : ℝ => ((s : ℂ) + x * I)⁻¹) :=
    (by fun_prop : Continuous (fun x : ℝ => (s : ℂ) + x * I)).inv₀
      (vertical_ne_zero hs)
  exact ⟨(hh (-r) (neg_ne_zero.mpr hr)).intervalIntegrable _ _,
    (hh r hr).intervalIntegrable _ _, (hv r hr).intervalIntegrable _ _,
    (hv (-r) (neg_ne_zero.mpr hr)).intervalIntegrable _ _⟩

/-- Combining the four edges under one interval integral. -/
theorem squareBoundaryIntegral_eq_integral {r : ℝ} {f : ℂ → ℂ}
    (hf : SquareBoundaryIntegrable r f) :
    squareBoundaryIntegral r f =
      ∫ x : ℝ in -r..r,
        f (x + (-r : ℝ) * I) - f (x + r * I) +
          I * f (r + x * I) - I * f ((-r : ℝ) + x * I) := by
  rcases hf with ⟨h₁, h₂, h₃, h₄⟩
  rw [intervalIntegral.integral_sub ((h₁.sub h₂).add (h₃.const_mul I))
    (h₄.const_mul I), intervalIntegral.integral_add (h₁.sub h₂) (h₃.const_mul I),
    intervalIntegral.integral_sub h₁ h₂]
  simp [squareBoundaryIntegral]

private theorem inverse_edges (r x : ℝ) :
    ((x : ℂ) + (-r : ℝ) * I)⁻¹ - ((x : ℂ) + r * I)⁻¹ +
      I * ((r : ℂ) + x * I)⁻¹ - I * (((-r : ℝ) : ℂ) + x * I)⁻¹ =
      (4 * I) * (r / (r ^ 2 + x ^ 2) : ℝ) := by
  apply Complex.ext <;>
    simp [Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
      sq, add_comm] <;>
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im] <;>
    ring_nf <;>
    simp only [← div_eq_mul_inv, Complex.div_ofReal_re, Complex.div_ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_div]

/-- The exact positively oriented Cauchy-kernel integral: `∮ dz/z = 2πi`. -/
theorem squareBoundaryIntegral_inv {r : ℝ} (hr : 0 < r) :
    squareBoundaryIntegral r (fun z => z⁻¹) = 2 * Real.pi * I := by
  rw [squareBoundaryIntegral_eq_integral (squareBoundaryIntegrable_inv hr.ne'),
    show (fun x : ℝ => ((x : ℂ) + (-r : ℝ) * I)⁻¹ -
        ((x : ℂ) + r * I)⁻¹ + I * ((r : ℂ) + x * I)⁻¹ -
        I * (((-r : ℝ) : ℂ) + x * I)⁻¹) =
      (fun x : ℝ => (4 * I) * (r / (r ^ 2 + x ^ 2) : ℝ)) from
      funext (inverse_edges r),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    integral_div_sq_add_sq]
  simp [hr.ne', Real.arctan_neg, Real.arctan_one]
  ring

/-- Multiplication of an integrand by a fixed complex scalar. -/
theorem squareBoundaryIntegral_const_mul (r : ℝ) (f : ℂ → ℂ) (c : ℂ) :
    squareBoundaryIntegral r (fun z => c * f z) = c * squareBoundaryIntegral r f := by
  simp only [squareBoundaryIntegral, intervalIntegral.integral_const_mul]
  ring

/-- Subtraction is compatible with the boundary expression whenever the edges are integrable. -/
theorem squareBoundaryIntegral_sub {r : ℝ} {f g : ℂ → ℂ}
    (hf : SquareBoundaryIntegrable r f) (hg : SquareBoundaryIntegrable r g) :
    squareBoundaryIntegral r (fun z => f z - g z) =
      squareBoundaryIntegral r f - squareBoundaryIntegral r g := by
  rcases hf with ⟨h₁, h₂, h₃, h₄⟩
  rcases hg with ⟨k₁, k₂, k₃, k₄⟩
  simp only [squareBoundaryIntegral, intervalIntegral.integral_sub h₁ k₁,
    intervalIntegral.integral_sub h₂ k₂, intervalIntegral.integral_sub h₃ k₃,
    intervalIntegral.integral_sub h₄ k₄]
  ring

end ArithCoh.Archimedean
