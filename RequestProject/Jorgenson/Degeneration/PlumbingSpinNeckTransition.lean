module
public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Produced holomorphic spin transition functions for the SAME plumbing swap.
Their reverse transition has the necessary opposite sign; composition is exactly one.
The root is the explicit `−i · exp(Log τ / 2)` (principal branch); no global
parameter-holomorphic root is claimed. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The neck spin root: the explicit square root `−i · exp(Log τ / 2)` of `−τ`. -/
def neckSpinRoot (τ : Parameter) : ℂ :=
  -(Complex.I * Complex.exp (Complex.log τ.value / 2))

theorem neckSpinRoot_square (τ : Parameter) : neckSpinRoot τ ^ 2 = -τ.value := by
  rw [neckSpinRoot, neg_sq, mul_pow, Complex.I_sq, ← Complex.exp_nat_mul]
  push_cast
  rw [show (2 : ℂ) * (Complex.log τ.value / 2) = Complex.log τ.value by ring,
    Complex.exp_log τ.nonzero]
  ring

theorem neckSpinRoot_ne_zero (τ : Parameter) : neckSpinRoot τ ≠ 0 := by
  intro h
  have he := neckSpinRoot_square τ
  rw [h,zero_pow (by decide : 2 ≠ 0)] at he
  exact τ.nonzero (neg_eq_zero.mp he.symm)

def neckSpinForward (τ : Parameter) (z : ℂ) : ℂ := neckSpinRoot τ / z

def neckSpinBackward (τ : Parameter) (z : ℂ) : ℂ := -neckSpinRoot τ / z

theorem neckSpinForward_holomorphic (τ : Parameter) :
    DifferentiableOn ℂ (neckSpinForward τ) {z | z ≠ 0} :=
  fun z hz => ((hasDerivAt_const z (neckSpinRoot τ)).div (hasDerivAt_id z) hz).differentiableAt.differentiableWithinAt

theorem neckSpinBackward_holomorphic (τ : Parameter) :
    DifferentiableOn ℂ (neckSpinBackward τ) {z | z ≠ 0} :=
  fun z hz => ((hasDerivAt_const z (-neckSpinRoot τ)).div (hasDerivAt_id z) hz).differentiableAt.differentiableWithinAt

theorem neckSpinForward_square (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    neckSpinForward τ z ^ 2 = deriv (neckSwap τ) z := by
  rw [(neckSwap_hasDerivAt τ hz).deriv]
  change (neckSpinRoot τ / z) ^ 2 = _
  rw [div_pow,neckSpinRoot_square]

theorem neckSpinBackward_square (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    neckSpinBackward τ z ^ 2 = deriv (neckSwap τ) z := by
  rw [(neckSwap_hasDerivAt τ hz).deriv]
  change (-neckSpinRoot τ / z) ^ 2 = _
  rw [div_pow,neg_sq,neckSpinRoot_square]

theorem neckSpinTransition_inverse (τ : Parameter) {z : ℂ} (hz : z ≠ 0) :
    neckSpinBackward τ (neckSwap τ z) * neckSpinForward τ z = 1 := by
  change (-neckSpinRoot τ / (τ.value / z)) * (neckSpinRoot τ / z) = 1
  have hr := neckSpinRoot_square τ
  field_simp [hz,τ.nonzero]
  linear_combination -hr

end ArithCoh.Jorgenson.Degeneration.Plumbing
