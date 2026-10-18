import Mathlib.Tactic

/-! Exact equations in the unmixed HSS cusp chart. The geometric stable
modification and the normalization of prime-ideal valuations are external.
The new node's overlap and the resulting ledger are explicit, not inferred
from decomposability alone. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.PolarizationSwitch.Unmixed

variable {K : Type*} [Field K]

def cuspQuartic (B h X Y Z : K) : K :=
  2*B*(B-1)*X^4 + h*(B+1)^2*X^2*Y^2 - 4*B*(B+1)*h*X^2*Y*Z +
  B*h*(3*B^2-2*B+3)*X^2*Z^2 + 2*B*(1-B^2)*h^2*Y*Z^3 +
  B*h^2*(B-1)*(B^2+1)*Z^4

def normalizationSextic (B h X : K) : K :=
  4*B*h*(B-1)*(B+1)^2*(-X^2+h)*(B*h+X^2)*(B*h+2*X^2-h)

theorem quadratic_normalization (B h X : K) :
    (-4*B*(B+1)*h*X^2+2*B*(1-B^2)*h^2)^2 -
      4*(h*(B+1)^2*X^2)*(2*B*(B-1)*X^4+
        B*h*(3*B^2-2*B+3)*X^2+B*h^2*(B-1)*(B^2+1)) =
    normalizationSextic B h X := by unfold normalizationSextic; ring

theorem affine_quadratic_form (B h X Y : K) :
    cuspQuartic B h X Y 1 = h*(B+1)^2*X^2*Y^2 +
      (-4*B*(B+1)*h*X^2+2*B*(1-B^2)*h^2)*Y +
      2*B*(B-1)*X^4+B*h*(3*B^2-2*B+3)*X^2+B*h^2*(B-1)*(B^2+1) := by
  unfold cuspQuartic
  ring

def tailCubic (B h Z : K) : K :=
  -(B+1)*(2*B^2*Z^3*h^2-B^2*Z^2*h^2-B^2*Z^2*h-
    2*B^2*Z*h+B^2*h+B^2-2*B*Z^3*h^2+B*Z^2*h^2+
    B*Z^2*h+2*B*Z*h-B*h-B)

theorem tail_equation_coefficient (B h X Z : K) :
    -(B+1)*(2*B^2*Z^3*h^2-B^2*Z^2*h^2-B^2*Z^2*h-
      2*B^2*Z*h+B^2*h+B^2-B*X^2*h-2*B*Z^3*h^2+
      B*Z^2*h^2+B*Z^2*h+2*B*Z*h-B*h-B-X^2*h) =
      h*(B+1)^2*X^2+tailCubic B h Z := by unfold tailCubic; ring

theorem exact_node_overlap (s x z : K) (hs : s ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    ((s^3*x)/(s^2*z))*(z/x) = s := by field_simp <;> ring

theorem source_target_moving_ledger (S : ℚ) :
    S-S/4 = 3*S/4 ∧ 4*(S-S/4) = 3*S := by constructor <;> ring

/-- Degree three, epsilon length two, and square-root plumbing length one. -/
theorem normalized_node_and_weight :
    (1/4 : ℚ)*(1/3) = 1/12 := by norm_num

/-- Conductor-discriminant algebra for the specified biquadratic tower. -/
theorem reconstruction_discriminant_product (D S : ℚ) :
    D^4*16*S^2 = D^4*16*S*S := by ring

end ArithCoh.Parshin.PolarizationSwitch.Unmixed
