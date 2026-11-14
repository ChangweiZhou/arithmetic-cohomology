module

public import RequestProject.Jorgenson.Degeneration.SpinLogFrame
public import Mathlib.Analysis.Fourier.AddCircle

/-! # Actual anti-periodic spin coefficients and the angular circle

The exponential half-frame gives anti-periodic coefficients on the angular
cover. Dividing by its unit-modulus angular half-mode yields a genuinely
periodic function, which descends to the actual quotient circle. This is an
explicit linear equivalence on coefficient functions, with exact reconstruction
and pointwise norm preservation. Hilbert completion is treated separately.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- Coefficients of the spin line on the angular covering, with its actual deck law. -/
def antiCoefficients : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Function.Antiperiodic f 1}
  zero_mem' := by intro θ; simp
  add_mem' hf hg := by intro θ; simp only [Pi.add_apply, hf θ, hg θ]; ring
  smul_mem' c f hf := by intro θ; simp only [Pi.smul_apply, hf θ, smul_neg]

instance antiCoefficientsCoeFun : CoeFun antiCoefficients (fun _ => ℝ → ℂ) :=
  ⟨fun f => f.val⟩

/-- The angular multiplier of the genuine logarithmic half-frame. -/
def halfPhase (θ : ℝ) : ℂ := angularMode 0 (1 / 2) θ

theorem halfPhase_norm (θ : ℝ) : ‖halfPhase θ‖ = 1 := angularMode_norm _ _ _

theorem halfPhase_ne_zero (θ : ℝ) : halfPhase θ ≠ 0 := by
  intro h
  have hn := halfPhase_norm θ
  rw [h, norm_zero] at hn
  norm_num at hn

theorem halfPhase_deck (θ : ℝ) : halfPhase (θ + 1) = -halfPhase θ :=
  half_mode_antiperiodic _ _

/-- Untwisting derives periodicity from the spin deck law. -/
theorem untwist_periodic (f : antiCoefficients) :
    Function.Periodic (fun θ => f θ / halfPhase θ) 1 := by
  intro θ
  change f (θ + 1) / halfPhase (θ + 1) = f θ / halfPhase θ
  rw [f.property θ, halfPhase_deck, neg_div_neg_eq]

/-- The periodic coefficient descends to the actual angular quotient. -/
def descendCoefficient (f : antiCoefficients) : AddCircle (1 : ℝ) → ℂ :=
  (untwist_periodic f).lift

@[simp] theorem descendCoefficient_coe (f : antiCoefficients) (θ : ℝ) :
    descendCoefficient f (θ : AddCircle (1 : ℝ)) = f θ / halfPhase θ := rfl

/-- Conversely, every genuine circle coefficient produces an anti-periodic spin coefficient. -/
def liftCoefficient (f : AddCircle (1 : ℝ) → ℂ) : antiCoefficients :=
  ⟨fun θ => halfPhase θ * f (θ : AddCircle (1 : ℝ)), by
    intro θ
    change halfPhase (θ + 1) * f ((θ + 1 : ℝ) : AddCircle (1 : ℝ)) =
      -(halfPhase θ * f (θ : AddCircle (1 : ℝ)))
    rw [halfPhase_deck, AddCircle.coe_add_period]
    exact neg_mul _ _⟩

@[simp] theorem liftCoefficient_apply (f : AddCircle (1 : ℝ) → ℂ) (θ : ℝ) :
    liftCoefficient f θ = halfPhase θ * f (θ : AddCircle (1 : ℝ)) := rfl

theorem lift_descend (f : antiCoefficients) : liftCoefficient (descendCoefficient f) = f := by
  apply Subtype.ext
  funext θ
  rw [liftCoefficient_apply, descendCoefficient_coe]
  exact mul_div_cancel₀ _ (halfPhase_ne_zero θ)

theorem descend_lift (f : AddCircle (1 : ℝ) → ℂ) : descendCoefficient (liftCoefficient f) = f := by
  funext q
  induction q using QuotientAddGroup.induction_on with
  | H θ =>
    rw [descendCoefficient_coe, liftCoefficient_apply]
    exact mul_div_cancel_left₀ _ (halfPhase_ne_zero θ)

/-- Exact correspondence between the actual spin deck law and circle coefficients. -/
def angularCoefficientEquiv : (AddCircle (1 : ℝ) → ℂ) ≃ₗ[ℂ] antiCoefficients where
  toFun := liftCoefficient
  invFun := descendCoefficient
  left_inv := descend_lift
  right_inv := lift_descend
  map_add' f g := by apply Subtype.ext; funext θ; exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext θ
    change halfPhase θ * (c * f _) = c * (halfPhase θ * f _)
    ring

theorem liftCoefficient_norm (f : AddCircle (1 : ℝ) → ℂ) (θ : ℝ) :
    ‖liftCoefficient f θ‖ = ‖f (θ : AddCircle (1 : ℝ))‖ := by
  rw [liftCoefficient_apply, norm_mul, halfPhase_norm, one_mul]

/-- The derived half-integral modes are exactly twists of the genuine circle Fourier modes. -/
theorem liftCoefficient_fourier (n : ℤ) (θ : ℝ) :
    liftCoefficient (fourier (T := (1 : ℝ)) n) θ = angularMode n (1 / 2) θ := by
  rw [liftCoefficient_apply, fourier_coe_apply]
  unfold halfPhase angularMode frequency
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The angular phase is the actual exponential half-frame multiplier. -/
theorem logHalfFrame_polar (s θ : ℝ) :
    logHalfFrame ((s : ℂ) + (2 * Real.pi * θ : ℝ) * Complex.I) =
      (Real.exp (s / 2) : ℂ) * halfPhase θ := by
  unfold logHalfFrame halfPhase angularMode
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  ring

/-- The actual pullback of a coordinate spin section has precisely this angular twist. -/
theorem logCoefficient_polar (f : ℂ → ℂ) (s θ : ℝ) :
    logCoefficient f ((s : ℂ) + (2 * Real.pi * θ : ℝ) * Complex.I) =
      halfPhase θ * ((Real.exp (s / 2) : ℂ) *
        f (Complex.exp ((s : ℂ) + (2 * Real.pi * θ : ℝ) * Complex.I))) := by
  rw [logCoefficient, logHalfFrame_polar]
  ring

end ArithCoh.Jorgenson.Degeneration.Spin
