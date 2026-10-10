module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Wentworth: genuine Banach-space inversion of a small mixing perturbation

For a general real Banach space H and an ARBITRARY bounded linear
endomorphism K of norm strictly below one, construct the inverse of
I+K from the convergent operator geometric series for -K.

This is the abstract operator-theoretic engine needed to move beyond
the prior single two-frequency Galerkin block. The conclusion that
I+K is invertible and its inverse norm bound are DERIVED, not assumptions
in the statement. K may mix infinitely many Fourier modes, and no
commutativity, finite-rank or nilpotence assumption is imposed.

Geometric comparison with Wentworth's actual exterior Dirichlet-to-
Neumann operator requires a separate derivation of the smallness
hypothesis. No generic surface P is constructed here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthSmallPerturbation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [CompleteSpace H]

/-- The actual unit of the Banach algebra of continuous endomorphisms.
The inverse is the *convergent Neumann series* Σ (-K)^n. -/
def perturbUnit (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    (H →L[ℝ] H)ˣ :=
  Units.oneSub (-K) (by simpa using hK)

/-- Extract the genuinely constructed inverse continuous linear map. -/
def perturbInverse (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    H →L[ℝ] H :=
  (↑((perturbUnit K hK)⁻¹) : H →L[ℝ] H)

/-- The unit's underlying operator is exactly I+K. -/
theorem perturbUnit_val (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    (perturbUnit K hK : H →L[ℝ] H) = 1 + K := by
  simp [perturbUnit]

/-- Left inverse is proved from the genuine Banach-algebra unit. -/
theorem perturb_left (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    (1 + K).comp (perturbInverse K hK) = 1 := by
  have hu : ((perturbUnit K hK : H →L[ℝ] H) *
      (perturbInverse K hK)) = 1 := by
    exact Units.mul_inv (perturbUnit K hK)
  rw [perturbUnit_val] at hu
  exact hu

/-- Right inverse uses the *other* unit identity (not an axiom or choice). -/
theorem perturb_right (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    (perturbInverse K hK).comp (1 + K) = 1 := by
  have hu : ((perturbInverse K hK) *
      (perturbUnit K hK : H →L[ℝ] H)) = 1 := by
    exact Units.inv_mul (perturbUnit K hK)
  rw [perturbUnit_val] at hu
  exact hu

/-- The extracted inverse solves (I+K)x=y for every Banach vector. -/
theorem perturb_solve (K : H →L[ℝ] H) (hK : ‖K‖ < 1)
    (y : H) :
    (1 + K) (perturbInverse K hK y) = y := by
  have h := congrArg (fun A : H →L[ℝ] H => A y) (perturb_left K hK)
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using h

theorem perturb_solve_unique (K : H →L[ℝ] H) (hK : ‖K‖ < 1)
    (x y : H) (hxy : (1 + K) x = y) :
    x = perturbInverse K hK y := by
  have h := congrArg (fun A : H →L[ℝ] H => A x) (perturb_right K hK)
  have hx : perturbInverse K hK ((1 + K) x) = x := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_apply] using h
  rw [hxy] at hx
  exact hx.symm

/-- Quantitative norm bound, not merely an algebraic inverse:
‖(I+K)⁻¹ y‖ ≤ ‖y‖/(1-‖K‖). -/
theorem perturb_inverse_bound
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) (y : H) :
    ‖perturbInverse K hK y‖ ≤ ‖y‖ / (1 - ‖K‖) := by
  let x := perturbInverse K hK y
  have he : x + K x = y := by
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] using
      (perturb_solve K hK y)
  have hx : x = y - K x := by
    apply eq_sub_iff_add_eq.mpr
    exact he
  have hnorm : ‖x‖ ≤ ‖y‖ + ‖K‖ * ‖x‖ := by
    calc
      ‖x‖ = ‖y - K x‖ := congrArg norm hx
      _ ≤ ‖y‖ + ‖K x‖ := norm_sub_le _ _
      _ ≤ ‖y‖ + ‖K‖ * ‖x‖ :=
        add_le_add_right (K.le_opNorm x) _
  have hpos : 0 < 1 - ‖K‖ := sub_pos.mpr hK
  apply (le_div_iff₀ hpos).2
  nlinarith

/-- The constructed operator inverse itself has the sharp Neumann
bound ‖(I+K)⁻¹‖ ≤ (1-‖K‖)⁻¹. -/
theorem perturb_inverse_opNorm_le
    (K : H →L[ℝ] H) (hK : ‖K‖ < 1) :
    ‖perturbInverse K hK‖ ≤ (1 - ‖K‖)⁻¹ := by
  have hp : 0 ≤ (1 - ‖K‖)⁻¹ :=
    inv_nonneg.mpr (sub_pos.mpr hK).le
  apply (perturbInverse K hK).opNorm_le_bound hp
  intro y
  simpa only [div_eq_mul_inv, mul_comm] using
    perturb_inverse_bound K hK y

end ArithCoh.Archimedean.WentworthSmallPerturbation

end
