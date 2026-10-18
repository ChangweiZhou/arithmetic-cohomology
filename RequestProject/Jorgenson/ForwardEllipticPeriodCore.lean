module

public import Mathlib.Data.Complex.Basic

/-!
# Original complex period declarations

Exact low-level extraction preserving public names and declaration bodies.
The declaration identities are preserved for the original elliptic period API.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardElliptic

def originalEllipticTau (a b : ℝ) : ℂ :=
  (a : ℂ) + (b : ℂ) * Complex.I

theorem originalEllipticTau_im (a b : ℝ) :
    (originalEllipticTau a b).im = b := by
  simp [originalEllipticTau, Complex.add_im, Complex.mul_im]


end ArithCoh.Jorgenson.ForwardElliptic
