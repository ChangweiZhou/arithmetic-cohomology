module

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes

/-! Exact original declarations moved to a narrow dependency-ready receiver.
All names and complete statements are preserved; old facades keep their imports. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- A literal half-integral Floquet character shift. -/
def halfTwist (ε : Bool) : ℝ := if ε then 1 / 2 else 0

def spinHalfFrequencyX (ε : Bool) (m : ℤ) : ℝ :=
  (m : ℝ) + halfTwist ε

def spinHalfFrequencyY (δ : Bool) (n : ℤ) : ℝ :=
  (n : ℝ) + halfTwist δ

/-- Genuine original differentiated operator's Fourier eigenvalue,
not a newly postulated spectral number. -/
def spinHalfEigenvalue (a b : ℝ) (ε δ : Bool) (m n : ℤ) : ℝ :=
  flatTorusEigenvalue a b
    (spinHalfFrequencyX ε m) (spinHalfFrequencyY δ n)

end ArithCoh.Jorgenson.ForwardFlatTorus
