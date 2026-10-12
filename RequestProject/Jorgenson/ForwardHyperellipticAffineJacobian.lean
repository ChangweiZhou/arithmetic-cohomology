module

public import RequestProject.Jorgenson.ForwardHyperellipticNodalGeometry
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The actual genus-two smoothing: local Jacobian and node parameter

For C_t : y^2 = (x^2-t)(1-x^2)(4-x^2), this file isolates two
original-equation calculations needed for compact geometric plumbing.

* For t outside {0,1,4}, the sextic and its *formal* x-derivative have no
  common complex zero. This is the affine Jacobian smoothness criterion.
* With tangent coordinates u=y-2x and v=y+2x, the exact equation has
  uv=-4t plus displayed higher-order terms. In particular the plumbing
  coordinate is not *literally* t without a further analytic coordinate
  change. The factor 4 matters to the finite period constant.

This module does NOT assert that an analytic plumbing chart, compact
hyperelliptic surface, integral symplectic marking, period matrix,
or spin characteristic has been constructed. No Lean compilation is
performed in this round; these are source-level proof candidates.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardHyperelliptic

/-- Polynomial obtained by differentiating the literal sextic in x.
The identification with the analytic derivative is elementary but is not
used as an unproved bridge to global compact smoothness here. -/
def sexticFormalDerivative (t x : ℂ) : ℂ :=
  2 * x * ((1 - x ^ 2) * (4 - x ^ 2) -
    (x ^ 2 - t) * ((1 - x ^ 2) + (4 - x ^ 2)))

/-- No multiple branch root, including the collision cases x=0, ±1, ±2,
when t is away from the discriminant values 0, 1, and 4. -/
theorem sextic_no_common_formalDerivative_zero (t x : ℂ)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht4 : t ≠ 4)
    (hr : genusTwoSextic t x = 0) :
    sexticFormalDerivative t x ≠ 0 := by
  have hroot : (x ^ 2 - t) * ((1 - x ^ 2) * (4 - x ^ 2)) = 0 := by
    simpa [genusTwoSextic, ellipticQuartic] using hr
  rcases mul_eq_zero.mp hroot with hA | hBC
  · have hxx : x ^ 2 = t := sub_eq_zero.mp hA
    have hx : x ≠ 0 := by
      intro hz
      apply ht0
      simpa [hz] using hxx.symm
    have hB : 1 - x ^ 2 ≠ 0 := by
      intro hz
      apply ht1
      calc
        t = x ^ 2 := hxx.symm
        _ = 1 := (sub_eq_zero.mp hz).symm
    have hC : 4 - x ^ 2 ≠ 0 := by
      intro hz
      apply ht4
      calc
        t = x ^ 2 := hxx.symm
        _ = 4 := (sub_eq_zero.mp hz).symm
    simp [sexticFormalDerivative, hA, hx, hB, hC]
  · rcases mul_eq_zero.mp hBC with hB | hC
    · have hxx : x ^ 2 = 1 := (sub_eq_zero.mp hB).symm
      have hx : x ≠ 0 := by
        intro hz
        have hh : (0 : ℂ) = 1 := by simpa [hz] using hxx
        norm_num at hh
      have hA : x ^ 2 - t ≠ 0 := by
        intro hz
        apply ht1
        calc
          t = x ^ 2 := (sub_eq_zero.mp hz).symm
          _ = 1 := hxx
      have hC : 4 - x ^ 2 ≠ 0 := by
        intro hz
        have hh : (1 : ℂ) = 4 := by
          calc
            (1 : ℂ) = x ^ 2 := hxx.symm
            _ = 4 := (sub_eq_zero.mp hz).symm
        norm_num at hh
      simp [sexticFormalDerivative, hB, hx, hA, hC]
    · have hxx : x ^ 2 = 4 := (sub_eq_zero.mp hC).symm
      have hx : x ≠ 0 := by
        intro hz
        have hh : (0 : ℂ) = 4 := by simpa [hz] using hxx
        norm_num at hh
      have hA : x ^ 2 - t ≠ 0 := by
        intro hz
        apply ht4
        calc
          t = x ^ 2 := (sub_eq_zero.mp hz).symm
          _ = 4 := hxx
      have hB : 1 - x ^ 2 ≠ 0 := by
        intro hz
        have hh : (1 : ℂ) = 4 := by
          calc
            (1 : ℂ) = x ^ 2 := sub_eq_zero.mp hz
            _ = 4 := hxx
        norm_num at hh
      simp [sexticFormalDerivative, hC, hx, hA, hB]

/-- Exact equation in the uncorrected tangent coordinates
u=y-2x, v=y+2x. The first smoothing coefficient is -4t. -/
theorem genusTwo_tangent_plumbing_identity (t x y : ℂ) :
    (y - 2 * x) * (y + 2 * x) =
      genusTwoEquation t x y - 4 * t - 5 * x ^ 4 + x ^ 6 +
        5 * t * x ^ 2 - t * x ^ 4 := by
  unfold genusTwoEquation genusTwoSextic ellipticQuartic
  ring

/-- Restriction of the exact tangent-coordinate equation to C_t. -/
theorem genusTwo_tangent_plumbing_on_curve (t x y : ℂ)
    (hcurve : genusTwoEquation t x y = 0) :
    (y - 2 * x) * (y + 2 * x) =
      -4 * t - 5 * x ^ 4 + x ^ 6 + 5 * t * x ^ 2 - t * x ^ 4 := by
  rw [genusTwo_tangent_plumbing_identity, hcurve]
  ring


/-- The explicit affine fibre satisfies the Jacobian smoothness criterion:
if the vertical partial derivative 2*y vanishes, then the nonzero
horizontal derivative is exactly -sexticFormalDerivative t x. -/
theorem genusTwo_affine_jacobian_nonzero (t x y : ℂ)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht4 : t ≠ 4)
    (hcurve : genusTwoEquation t x y = 0) :
    sexticFormalDerivative t x ≠ 0 ∨ 2 * y ≠ 0 := by
  by_cases hy : y = 0
  · left
    apply sextic_no_common_formalDerivative_zero t x ht0 ht1 ht4
    have hr : genusTwoSextic t x = 0 := by
      have h := hcurve
      unfold genusTwoEquation at h
      rw [hy] at h
      simpa using h
    exact hr
  · right
    exact mul_ne_zero (by norm_num) hy

/-- At every affine ramification point, the coefficient of dy in
the locally regular form dx/y = 2 dy/f'(x) has nonzero denominator.
The holomorphic implicit function theorem and actual differential
pullback remain separate geometric constructions. -/
theorem genusTwo_branch_implicit_regular (t x : ℂ)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht4 : t ≠ 4)
    (hcurve : genusTwoEquation t x 0 = 0) :
    sexticFormalDerivative t x ≠ 0 := by
  have h := genusTwo_affine_jacobian_nonzero t x 0 ht0 ht1 ht4 hcurve
  rcases h with h | h
  · exact h
  · exact False.elim (h (by ring))


/-- The total family equation is EXACTLY linear in the smoothing parameter.
The coefficient is the original elliptic normalization quartic. -/
theorem genusTwo_family_parameter_linear (t x y : ℂ) :
    genusTwoEquation t x y =
      genusTwoEquation 0 x y + t * ellipticQuartic x := by
  unfold genusTwoEquation genusTwoSextic
  ring

/-- The original smoothing parameter is transverse to the central node:
the parameter partial derivative has value +4 there. The smoothing
term in tangent coordinates is accordingly -4t, consistently with
genusTwo_tangent_plumbing_identity. -/
theorem genusTwo_family_parameter_derivative_at_node :
    ellipticQuartic (0 : ℂ) = 4 :=
  ellipticQuartic_at_zero

theorem genusTwo_family_smooth_total_node_coefficient_ne_zero :
    ellipticQuartic (0 : ℂ) ≠ 0 := by
  rw [genusTwo_family_parameter_derivative_at_node]
  norm_num

end ArithCoh.Jorgenson.ForwardHyperelliptic
