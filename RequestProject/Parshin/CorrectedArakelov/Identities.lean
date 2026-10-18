module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CorrectedArakelov

/-- Genus-three elimination of the admissible self-intersection.
Both geometric comparison identities are explicit inputs. No sign of G is used. -/
theorem corrected_identity (W A G phiFin phiInf epsilon : ℝ)
    (hGS : G = (7/4)*A-(phiFin+phiInf)) (hAr : W = A+epsilon) :
    W = (4/7)*(G+phiInf)+(epsilon+(4/7)*phiFin) := by linarith

/-- The two graph-invariant identities imply the corrected local cost. -/
theorem combined_correction (lambda epsilon phi tau theta L : ℝ)
    (hZ : lambda = phi/21+(L+epsilon)/12)
    (hC : 28*lambda = 12*tau+theta/2+2*L) :
    epsilon+(4/7)*phi = 12*lambda-L ∧
    epsilon+(4/7)*phi = (36/7)*tau+(3/14)*theta-L/7 := by
  constructor <;> linarith

theorem bridge_correction (lambda epsilon phi l : ℝ)
    (hZ : lambda = phi/21+(l+epsilon)/12)
    (hBridge : 28*lambda = 8*l) :
    epsilon+(4/7)*phi = (17/7)*l := by linarith

theorem correction_nonnegative (epsilon phi : ℝ)
    (he : 0 ≤ epsilon) (hp : 0 ≤ phi) : 0 ≤ epsilon+(4/7)*phi := by linarith

/-- A bridge has no toric cycle cost, while its corrected cost is positive. -/
theorem separating_correction_positive (l : ℝ) (hl : 0 < l) :
    0 < (17/7:ℝ)*l := by positivity

theorem bridge_cost_not_uniformly_bounded :
    ¬ ∃ C : ℝ, ∀ l : ℝ, 0 ≤ l → (17/7)*l ≤ C := by
  rintro ⟨C, h⟩
  have hm : 0 ≤ max C 0 := le_max_right _ _
  have hc : C ≤ max C 0 := le_max_left _ _
  have hh := h (max C 0+1) (by linarith)
  linarith

end ArithCoh.Parshin.CorrectedArakelov
