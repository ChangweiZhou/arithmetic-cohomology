module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 5: Wentworth/Deligne constants
Consumer interface for c_g and a(g); constant relation PROVED.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section DeligneConstants

/-- Wentworth's analytic constants (consumer interface).
`zetaPrimeNegOne` is the named real constant `ζ'(−1)`; the Wentworth
stream owns its primary formalization. -/
structure WentworthConstants where
  g : ℕ
  zetaPrimeNegOne : ℝ

namespace WentworthConstants

variable (C : WentworthConstants)

/-- `c_1 = −8log(2π)`. -/
def wc_c1 : ℝ := -8 * Real.log (2 * Real.pi)

/-- `c_0 = −24ζ'(−1)+1−6log(2π)−2log2`. -/
def wc_c0 : ℝ :=
  -24 * C.zetaPrimeNegOne + 1 - 6 * Real.log (2 * Real.pi) - 2 * Real.log 2

/-- `c_g = (1−g)c_0 + g·c_1`. -/
def wc_cg : ℝ := (1 - (C.g : ℝ)) * C.wc_c0 + (C.g : ℝ) * wc_c1

/-- `a(0) = 24ζ'(−1)−1+2log2+2log(2π)`. -/
def wc_a0 : ℝ :=
  24 * C.zetaPrimeNegOne - 1 + 2 * Real.log 2 + 2 * Real.log (2 * Real.pi)

/-- `a(g) = (1−g)a(0)` (Deligne's conjecture, Jorgenson). -/
def wc_ag : ℝ := (1 - (C.g : ℝ)) * C.wc_a0

/-- `ε_{g,d} = (2π)^{g−1−d}`. -/
def wc_eps (d : ℕ) : ℝ := (2 * Real.pi) ^ (((C.g : ℤ) - 1 - (d : ℤ)))

/-- The constant relation (PROVED): `a(g) + c_g + 4(g+1)log(2π) = 0`.
NOTE: the goal notes record `4π(g+1)log(2π)`; the algebra from the
definitions gives no π factor — flagged as a likely transcription error
in the notes. -/
theorem wc_sum_relation :
    C.wc_ag + C.wc_cg + 4 * ((C.g : ℝ) + 1) * Real.log (2 * Real.pi) = 0 := by
  unfold wc_ag wc_cg wc_a0 wc_c0 wc_c1
  push_cast
  ring

end WentworthConstants


end DeligneConstants

end ArithCoh.Archimedean