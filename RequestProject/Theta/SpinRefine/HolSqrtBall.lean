module

public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Holomorphic logarithms and square roots on a disc

A nowhere-vanishing holomorphic function on an open disc `ball c r ⊆ ℂ` has a holomorphic
logarithm (`exists_log_of_ball`) and hence a holomorphic square root (`exists_sqrt_of_ball`).

Route: Mathlib's Morera theorem on a disc (`DifferentiableOn.isExactOn_ball`) gives a primitive
`g` of `f'/f`; then `f · exp(-g)` has zero derivative on the (preconnected) disc, so it is a
nonzero constant `K = exp(log K)`, and `exp(g + log K) = f`. The square root is `exp((g+log K)/2)`.
-/

@[expose] public noncomputable section

open Metric Set

namespace ArithCoh.Theta.SpinRefine

/-- **Holomorphic logarithm on a disc.** -/
theorem exists_log_of_ball {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c r) ∧ ∀ z ∈ ball c r, Complex.exp (g z) = f z := by
  have hd : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball c r) :=
    (hf.deriv isOpen_ball).div hf h0
  obtain ⟨g, hg⟩ := hd.isExactOn_ball
  have hgd : DifferentiableOn ℂ g (ball c r) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  have hF : ∀ z ∈ ball c r, HasDerivAt (fun w => f w * Complex.exp (-g w)) 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      ((hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he := (hg z hz).neg.cexp
    convert hfz.mul he using 1
    field_simp [h0 z hz]
    ring
  rcases (ball c r).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · exact ⟨g, hgd, by simp [he]⟩
  have hFd : DifferentiableOn ℂ (fun w => f w * Complex.exp (-g w)) (ball c r) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball c r, f z * Complex.exp (-g z) = f z₀ * Complex.exp (-g z₀) :=
    fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected hFd
      (fun w hw => (hF w hw).deriv) hz hz₀
  set K := f z₀ * Complex.exp (-g z₀)
  have hK : K ≠ 0 := mul_ne_zero (h0 z₀ hz₀) (Complex.exp_ne_zero _)
  refine ⟨fun z => g z + Complex.log K, hgd.add_const _, fun z hz => ?_⟩
  rw [Complex.exp_add, Complex.exp_log hK, ← hconst z hz, mul_comm, mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, mul_one]

/-- **Holomorphic square root on a disc.** -/
theorem exists_sqrt_of_ball {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hf : DifferentiableOn ℂ f (ball c r))
    (h0 : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (ball c r) ∧ ∀ z ∈ ball c r, s z ^ 2 = f z := by
  obtain ⟨g, hg, hgf⟩ := exists_log_of_ball hf h0
  refine ⟨fun z => Complex.exp (g z / 2), (hg.div_const 2).cexp, fun z hz => ?_⟩
  rw [← Complex.exp_nat_mul, ← hgf z hz]
  congr 1
  push_cast
  ring

end ArithCoh.Theta.SpinRefine
