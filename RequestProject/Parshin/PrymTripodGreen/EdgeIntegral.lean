module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymTripodGreen

/-- The standard polynomial interpolating endpoint resistances A and B
along an edge of length ell and endpoint resistance R. Its identification
with a particular continuous metric graph is a separate producer. -/
def edgeResistanceInterpolation (A B ell R x : ℝ) : ℝ :=
  A + (B - A) * x / ell + x * (ell - x) * (ell - R) / ell ^ 2

def edgeResistanceDerivative (A B ell R x : ℝ) : ℝ :=
  (B - A) / ell + (ell - 2 * x) * (ell - R) / ell ^ 2

theorem edgeResistanceInterpolation_hasDerivAt (A B ell R x : ℝ) :
    HasDerivAt (edgeResistanceInterpolation A B ell R)
      (edgeResistanceDerivative A B ell R x) x := by
  unfold edgeResistanceInterpolation edgeResistanceDerivative
  convert ((hasDerivAt_const x A).add
    (((hasDerivAt_id x).const_mul (B - A)).div_const ell)).add
    ((((hasDerivAt_id x).mul
      ((hasDerivAt_const x ell).sub (hasDerivAt_id x))).mul_const (ell - R)).div_const
        (ell ^ 2)) using 1
  dsimp
  ring

theorem deriv_edgeResistanceInterpolation (A B ell R x : ℝ) :
    deriv (edgeResistanceInterpolation A B ell R) x =
      edgeResistanceDerivative A B ell R x :=
  (edgeResistanceInterpolation_hasDerivAt A B ell R x).deriv

@[simp] theorem edgeResistanceInterpolation_zero (A B ell R : ℝ) :
    edgeResistanceInterpolation A B ell R 0 = A := by
  simp [edgeResistanceInterpolation]

theorem edgeResistanceInterpolation_length (A B ell R : ℝ) (hell : ell ≠ 0) :
    edgeResistanceInterpolation A B ell R ell = B := by
  simp [edgeResistanceInterpolation, hell]

/-- The affine square is integrated from its cubic primitive, with no
integral value supplied as a hypothesis. -/
theorem intervalIntegral_affine_square (u v ell : ℝ) :
    (∫ x : ℝ in 0..ell, (u + v * x) ^ 2) =
      u ^ 2 * ell + u * v * ell ^ 2 + v ^ 2 * ell ^ 3 / 3 := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => u ^ 2 * x + u * v * x ^ 2 + (v ^ 2 / 3) * x ^ 3)
    (a := 0) (b := ell) (f' := fun x : ℝ => (u + v * x) ^ 2) ?_ ?_
  · simpa only [zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero, sub_zero, div_mul_eq_mul_div] using hi
  · intro x _
    convert (((hasDerivAt_id x).const_mul (u ^ 2)).add
      (((hasDerivAt_id x).pow 2).const_mul (u * v))).add
      (((hasDerivAt_id x).pow 3).const_mul (v ^ 2 / 3)) using 1
    dsimp
    ring
  · exact (by fun_prop : Continuous (fun x : ℝ => (u + v * x) ^ 2)).intervalIntegrable _ _

/-- Centering the affine slope makes the cross term vanish over the edge. -/
theorem intervalIntegral_centered_affine_square (u v ell : ℝ) (hell : ell ≠ 0) :
    (∫ x : ℝ in 0..ell, (u + v * (1 - 2 * x / ell)) ^ 2) =
      u ^ 2 * ell + v ^ 2 * ell / 3 := by
  have he : (fun x : ℝ => (u + v * (1 - 2 * x / ell)) ^ 2) =
      (fun x : ℝ => ((u + v) + (-2 * v / ell) * x) ^ 2) := by
    funext x
    congr 1
    field_simp [hell]
    ring
  rw [he, intervalIntegral_affine_square]
  field_simp [hell]
  ring

theorem edgeResistanceDerivative_centered (A B ell R x : ℝ) (hell : ell ≠ 0) :
    edgeResistanceDerivative A B ell R x =
      (B - A) / ell + (1 - R / ell) * (1 - 2 * x / ell) := by
  unfold edgeResistanceDerivative
  field_simp [hell]

/-- The actual interval integral of the polynomial derivative squared. -/
theorem edgeResistanceDerivative_energy (A B ell R : ℝ) (hell : 0 < ell) :
    (∫ x : ℝ in 0..ell, edgeResistanceDerivative A B ell R x ^ 2) =
      (B - A) ^ 2 / ell + ell / 3 * (1 - R / ell) ^ 2 := by
  have he : (fun x : ℝ => edgeResistanceDerivative A B ell R x ^ 2) =
      (fun x : ℝ => ((B - A) / ell + (1 - R / ell) * (1 - 2 * x / ell)) ^ 2) := by
    funext x
    rw [edgeResistanceDerivative_centered A B ell R x hell.ne']
  rw [he, intervalIntegral_centered_affine_square _ _ _ hell.ne']
  field_simp [hell.ne']

/-- This form integrates Lean's actual derivative, rather than a declared
slope function. The derivative identity was proved above. -/
theorem edgeResistanceInterpolation_deriv_energy (A B ell R : ℝ) (hell : 0 < ell) :
    (∫ x : ℝ in 0..ell, (deriv (edgeResistanceInterpolation A B ell R) x) ^ 2) =
      (B - A) ^ 2 / ell + ell / 3 * (1 - R / ell) ^ 2 := by
  simp_rw [deriv_edgeResistanceInterpolation]
  exact edgeResistanceDerivative_energy A B ell R hell

/-- The one-quarter edge-energy formula used in tau computations, still
without asserting a continuous-graph resistance realization. -/
theorem edgeResistanceInterpolation_quarter_energy (A B ell R : ℝ) (hell : 0 < ell) :
    (1 / 4 : ℝ) *
        (∫ x : ℝ in 0..ell, (deriv (edgeResistanceInterpolation A B ell R) x) ^ 2) =
      (B - A) ^ 2 / (4 * ell) + ell / 12 * (1 - R / ell) ^ 2 := by
  rw [edgeResistanceInterpolation_deriv_energy A B ell R hell]
  field_simp [hell.ne']
  ring

end ArithCoh.Parshin.PrymTripodGreen
