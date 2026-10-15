import RequestProject.Parshin.IntrinsicDescent.Deck.Group
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Deck.G00
open Certificate
def pullV : Polynomial GQ := homogeneousPull Vcoeff (matrix 0 0) (matrix 0 1) (matrix 0 2) (matrix 0 3)
theorem preserves_parameter : (homogeneousPull Ncoeff (matrix 0 0) (matrix 0 1) (matrix 0 2) (matrix 0 3))^2*D=N^2*(homogeneousPull Dcoeff (matrix 0 0) (matrix 0 1) (matrix 0 2) (matrix 0 3)) := by
  unfold homogeneousPull N D
  rw [← poly_pow,← poly_pow,← poly_mul,← poly_mul]
  apply polynomial_eq
  decide +kernel
end ArithCoh.Parshin.IntrinsicDescent.Deck.G00
