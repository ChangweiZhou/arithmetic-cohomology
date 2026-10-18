module

public import RequestProject.Jorgenson.ForwardKroneckerLambertLogProduct
public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Actual Dedekind eta at tau=i versus the Kronecker Lambert series

This is an original-object bridge: Mathlib's genuine modular eta at
the literal square period i, rather than a free eta constant.

The eta product, the q-nome and the Lambert/log identity are constructed
separately. Combining them fixes the factor pi/12 and the sign of the
eta term in the square torus spectral determinant.

This does NOT presume the Kronecker finite-part theorem, the actual
general-elliptic torus normalization, or the Jorgenson genus-one anchor.
Lean source only; no compilation or kernel/audit run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardKronecker

open Complex
open scoped UpperHalfPlane BigOperators

def squareEtaNome : ℝ := Real.exp (-2 * Real.pi)

theorem squareEtaNome_pos : 0 < squareEtaNome := by
  unfold squareEtaNome
  positivity

theorem squareEtaNome_lt_one : squareEtaNome < 1 := by
  unfold squareEtaNome
  rw [Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

def squareEtaPeriod : ℍ :=
  ⟨Complex.I, by
    change 0 < (Complex.I : ℂ).im
    simp⟩

theorem squareEtaPeriod_coe : (squareEtaPeriod : ℂ) = Complex.I := rfl

theorem squareEtaPeriod_im : squareEtaPeriod.im = 1 := by
  simp [squareEtaPeriod]

/-- The actual eta q-product coefficient at tau=i is the real
positive power of exp(-2*pi). -/
theorem eta_q_at_square (n : ℕ) :
    ModularForm.eta_q n Complex.I =
      (squareEtaNome ^ (n + 1) : ℂ) := by
  rw [ModularForm.eta_q_eq_pow]
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I) =
      (squareEtaNome : ℂ) := by
    unfold squareEtaNome
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [he]

/-- Each actual eta factor is strictly positive at the square period,
so its complex modulus is the ordinary positive real factor. -/
theorem eta_factor_norm_square (n : ℕ) :
    ‖1 - ModularForm.eta_q n Complex.I‖ =
      1 - squareEtaNome ^ (n + 1) := by
  rw [eta_q_at_square]
  have hq : squareEtaNome ^ (n + 1) < 1 :=
    (pow_le_of_le_one squareEtaNome_pos.le squareEtaNome_lt_one.le
      (by omega)).trans_lt squareEtaNome_lt_one
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hq.le)]

/-- Genuine eta logarithm at i, with no free scalar normalization
and with the actual q-product factor -pi/12. -/
theorem squareEta_log_norm_eq_log_product :
    Real.log ‖ModularForm.eta Complex.I‖ =
      -Real.pi / 12 +
        ∑' n : ℕ, Real.log (1 - squareEtaNome ^ (n + 1)) := by
  have h := eta_log_norm_eq_log_product squareEtaPeriod
  rw [squareEtaPeriod_coe, squareEtaPeriod_im] at h
  simp_rw [eta_factor_norm_square] at h
  simpa only [mul_one] using h

/-- Actual square eta product/Lambert identity: this expression is
computed from the modular eta function, not installed as an axiom. -/
theorem squareEta_log_norm_eq_lambert :
    Real.log ‖ModularForm.eta Complex.I‖ =
      -Real.pi / 12 -
        ∑' k : ℕ,
          squareEtaNome ^ (k + 1) /
            ((k + 1 : ℕ) * (1 - squareEtaNome ^ (k + 1))) := by
  rw [squareEta_log_norm_eq_log_product]
  have h := kroneckerLambert_eq_negativeLogProduct
    squareEtaNome squareEtaNome_pos squareEtaNome_lt_one
  have hlog :
      (∑' n : ℕ, Real.log (1 - squareEtaNome ^ (n + 1))) =
        -(∑' n : ℕ, -Real.log (1 - squareEtaNome ^ (n + 1))) := by
    simp only [tsum_neg, neg_neg]
  rw [hlog, ← h]
  ring

end ArithCoh.Jorgenson.ForwardKronecker
