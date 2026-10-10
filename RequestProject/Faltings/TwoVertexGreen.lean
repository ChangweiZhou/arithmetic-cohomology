import RequestProject.Faltings.SharedGraph
import Mathlib.Tactic

/-!
# Faltings 2021, page 83: separating one-node example

The Green matrix here is NOT supplied as a hypothesis. We construct it
and verify both (1) the graph Poisson equation and (2) zero average
for the actual genus-weighted probability measure. We then derive
the canonical-divisor energy and delta leading coefficient.

Source audit: page 83 of the supplied 2021 paper *prints a minus sign*
in the off-diagonal entry g_Gamma(A1,A2). The negative sign is
incompatible with zero-average normalization and the printed K-energy.
The Poisson/normalization equations force the *positive* off-diagonal
entry used below. This discrepancy is documented, not silently hidden.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Degeneration

/-- One separating edge, with vertices false (genus a) and true (genus b).
The graph measure has masses a/(a+b) and b/(a+b). -/
def twoVertexMass (a b : ℝ) (v : Bool) : ℝ :=
  if v then b / (a + b) else a / (a + b)

/-- Graph Laplacian on a single edge of length s. -/
def twoVertexLaplacian (s : ℝ) (f : Bool → ℝ) (v : Bool) : ℝ :=
  if v then (f true - f false) / s else (f false - f true) / s

/-- The source-normalized Green matrix, with negative diagonal and
positive off-diagonal. This sign is also forced by the Poisson equation. -/
def twoVertexGreen (s a b : ℝ) (p q : Bool) : ℝ :=
  if p then
    if q then -s * a ^ 2 / (a + b) ^ 2 else s * a * b / (a + b) ^ 2
  else
    if q then s * a * b / (a + b) ^ 2 else -s * b ^ 2 / (a + b) ^ 2

theorem twoVertexGreen_symm (s a b : ℝ) (p q : Bool) :
    twoVertexGreen s a b p q = twoVertexGreen s a b q p := by
  cases p <;> cases q <;> rfl

/-- The actual finite Poisson equation Delta g(p,-)=mu-delta_p. -/
theorem twoVertexGreen_poisson (s a b : ℝ)
    (hs : s ≠ 0) (hg : a + b ≠ 0) (p q : Bool) :
    twoVertexLaplacian s (twoVertexGreen s a b p) q =
      twoVertexMass a b q - (if q = p then 1 else 0) := by
  cases p <;> cases q <;>
    simp [twoVertexLaplacian, twoVertexGreen, twoVertexMass] <;>
    field_simp [hs, hg] <;> ring

/-- The genus-weighted mean is zero, fixing the Green constant uniquely. -/
theorem twoVertexGreen_mean_zero (s a b : ℝ)
    (hg : a + b ≠ 0) (p : Bool) :
    twoVertexMass a b false * twoVertexGreen s a b p false +
      twoVertexMass a b true * twoVertexGreen s a b p true = 0 := by
  cases p <;>
    simp [twoVertexMass, twoVertexGreen] <;>
    field_simp [hg] <;> ring

/-- For positive edge length and genera the off-diagonal Green entry
is strictly positive. Its sign is not a matter of choosing a constant. -/
theorem twoVertexGreen_offdiag_pos (s a b : ℝ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    0 < twoVertexGreen s a b false true := by
  have hg : 0 < a + b := add_pos ha hb
  have hp : 0 < s * a * b / (a + b) ^ 2 :=
    div_pos (mul_pos (mul_pos hs ha) hb) (sq_pos_of_pos hg)
  simpa [twoVertexGreen] using hp

/-- A proof-level regression test of the 2021 paper's printed
off-diagonal minus sign (p.83), under positive genera and length. -/
theorem printed_negative_offdiag_incompatible (s a b : ℝ)
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    twoVertexGreen s a b false true ≠ -s * a * b / (a + b) ^ 2 := by
  have hp := twoVertexGreen_offdiag_pos s a b hs ha hb
  have hn : 0 < s * a * b / (a + b) ^ 2 :=
    div_pos (mul_pos (mul_pos hs ha) hb)
      (sq_pos_of_pos (add_pos ha hb))
  intro h
  have hpositive : 0 < s * a * b / (a + b) ^ 2 := hn
  simp only [twoVertexGreen, if_true, if_false] at h
  have hneg : -(s * a * b) / (a + b) ^ 2 =
      -(s * a * b / (a + b) ^ 2) := by ring
  have heq : s * a * b / (a + b) ^ 2 =
      -(s * a * b / (a + b) ^ 2) := by
    convert h using 1 <;> ring
  linarith

/-- The admissible canonical vertex coefficients (one incident node).
Here K(A1)=2a-1 and K(A2)=2b-1. -/
def twoVertexCanonicalEnergy (s a b : ℝ) : ℝ :=
  (2 * a - 1) ^ 2 * twoVertexGreen s a b false false +
    2 * (2 * a - 1) * (2 * b - 1) * twoVertexGreen s a b false true +
    (2 * b - 1) ^ 2 * twoVertexGreen s a b true true

/-- This recovers the canonical energy displayed on p.83 and independently
checks the off-diagonal sign via the square (a-b)^2. -/
theorem twoVertexCanonicalEnergy_eq (s a b : ℝ)
    (hg : a + b ≠ 0) :
    twoVertexCanonicalEnergy s a b =
      -s * (a - b) ^ 2 / (a + b) ^ 2 := by
  dsimp [twoVertexCanonicalEnergy, twoVertexGreen]
  field_simp [hg]
  ring

/-- In the separating case the edge's cycle weight is zero. Its remaining
combinatorial delta expression is K^2+4(g-1)c+s. -/
def twoVertexDeltaExpression (s a b : ℝ) : ℝ :=
  twoVertexCanonicalEnergy s a b +
    4 * (a + b - 1) * (s * a * b / (a + b) ^ 2) + s

/-- Faltings's separating-node leading coefficient, derived from the
actual Green matrix rather than postulated as the target slope. -/
theorem twoVertexDeltaExpression_eq (s a b : ℝ)
    (hg : a + b ≠ 0) :
    twoVertexDeltaExpression s a b = 4 * s * a * b / (a + b) := by
  rw [twoVertexDeltaExpression, twoVertexCanonicalEnergy_eq s a b hg]
  field_simp [hg]
  ring

end ArithCoh.Faltings.Degeneration
