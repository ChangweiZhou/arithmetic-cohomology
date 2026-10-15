module

public import RequestProject.Jorgenson.ForwardOriginalSpinZeroModeCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are reexported from narrow cores whose validation
belongs to separate source-bound receipts. Original imports and all unmoved
bytes are preserved; retained historical commentary and remaining proof
bodies are not newly validated here. -/

public import RequestProject.Jorgenson.ForwardFlatTorusHalfFrequencyCore

public import RequestProject.Jorgenson.ForwardFlatTorusFourierModes
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# GENUINE half-characteristic Fourier spectrum on the complex elliptic torus

Jorgenson's elliptic anchor must treat spin/character-twisted spectral
operators, not just the untwisted square scalar determinant.

For a flat line character with holonomies (-1)^epsilon, (-1)^delta
around the two primitive cycles, the genuine Fourier plane wave has
frequencies m+epsilon/2 and n+delta/2. The original differentiated
flat-torus differential expression therefore has eigenvalue

  λ_(m,n;eps,del) = 4*pi²/b² *
    ((n+del/2-a*(m+eps/2))² + b²*(m+eps/2)²).

We specialize to the ACTUAL half-characteristics epsilon,delta∈{0,1}
and prove the nontrivial ones have a UNIFORM SPECTRAL GAP:

  λ_(m,n) >= flatTorusCoercivity(a,b)/4 > 0.

This is an original spectral producer needed for twisted determinant
and the absence of a zero mode in nontrivial spin sectors. It does
NOT yet construct the global spin bundle on a plumbed compact
genus-two surface, nor give the spectral determinant or Quillen
constant of the elliptic flat line.

This module supplies the differentiated half-spin modes and their spectral gap.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def spinHalfPlaneWave (ε δ : Bool) (m n : ℤ) (x y : ℝ) : ℂ :=
  flatPlaneWave (spinHalfFrequencyX ε m)
    (spinHalfFrequencyY δ n) x y

theorem spinHalfPlaneWave_eigenfunction (a b : ℝ)
    (ε δ : Bool) (m n : ℤ) (x y : ℝ) :
    flatTorusLaplacian a b (spinHalfPlaneWave ε δ m n) x y =
      (spinHalfEigenvalue a b ε δ m n : ℂ) *
        spinHalfPlaneWave ε δ m n x y := by
  exact flatTorusLaplacian_planeWave a b
    (spinHalfFrequencyX ε m) (spinHalfFrequencyY δ n) x y

end ArithCoh.Jorgenson.ForwardFlatTorus
