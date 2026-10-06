module

public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.LinearAlgebra.Complex.Module

/-!
# The chart Dolbeault expression is an actual exterior derivative

The complementary form `t dz` is represented here by a genuine continuous
alternating one-form on the real tangent plane. Its Mathlib exterior derivative
is proved equal to `localDbarComplementary t`, under real differentiability of
`t` at the point in question. This identifies the complete two-form, not only
its coefficient in the oriented frame, and derives the integration density
from that identification.

This is a single complex-coordinate-chart result. It does not provide bundle
transition maps, global gluing, compact-fibre Stokes, or analytic regularization.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- The holomorphic part of a real-linear one-form contributes nothing when
wedged with `dz`. The anti-holomorphic coefficient is computed from the map. -/
theorem wedgeOne_eq_dbarCoefficient (A : ℂ →L[ℝ] ℂ) :
    wedgeOne A dz = wedgeOne (form01 (dbarCoefficient A)) dz := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply Complex.basisOneI.ext_alternating
  intro v _hv
  change wedgeOne A dz (fun j => Complex.basisOneI (v j)) =
    wedgeOne (form01 (dbarCoefficient A)) dz (fun j => Complex.basisOneI (v j))
  simp only [wedgeOne_apply, dz_apply]
  generalize h0 : v 0 = a
  generalize h1 : v 1 = b
  fin_cases a <;> fin_cases b <;>
    simp [Complex.coe_basisOneI, h0, h1, form01, dbarCoefficient_apply]
  all_goals ring_nf
  all_goals simp [Complex.I_sq, sub_eq_add_neg]

/-- Exterior differentiation of the actual one-form `t dz` is `Dt ∧ dz`.
The derivative is computed from the scalar function and the fixed one-form. -/
theorem extDeriv_form10_eq_wedge {t : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t z) :
    extDeriv (fun w => t w •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) dz) z =
      wedgeOne (fderiv ℝ t z) dz := by
  unfold extDeriv
  rw [fderiv_smul_const (𝕜 := ℝ) (𝕜' := ℂ) ht
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) dz)]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth_apply, Fin.one_succAbove_zero,
    smul_eq_mul, sub_eq_add_neg]

/-- The chart's complementary Dolbeault differential equals Mathlib's exterior
derivative of the literal complementary `(1,0)` form. No comparison is assumed. -/
theorem extDeriv_form10_eq_localDbarComplementary {t : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t z) :
    extDeriv (fun w => t w •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) dz) z =
      localDbarComplementary t z := by
  rw [extDeriv_form10_eq_wedge ht]
  exact wedgeOne_eq_dbarCoefficient (fderiv ℝ t z)

/-- The previously fixed density is the coefficient of a genuine exterior
derivative in the positive real frame `(1,i)`. -/
theorem extDeriv_form10_orientedCoefficient {t : ℂ → ℂ} {z : ℂ}
    (ht : DifferentiableAt ℝ t z) :
    orientedCoefficient (extDeriv (fun w => t w •
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) dz) z) =
      2 * Complex.I * localDbar t z := by
  rw [extDeriv_form10_eq_localDbarComplementary ht]
  exact localDbarComplementary_coefficient t z

end ArithCoh.Archimedean
