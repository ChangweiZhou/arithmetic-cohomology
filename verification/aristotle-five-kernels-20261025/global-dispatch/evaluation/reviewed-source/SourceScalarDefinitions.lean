import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Ring.Units

/-! Definition-only packet. No result is claimed proved and no proof holes or
axioms are introduced. The task's requested theorems are specified in REQUEST.txt.

Import repair for Lean 4.28 / Mathlib `v4.28.0`: the module
`Mathlib.Algebra.GroupPower.Lemmas` no longer exists; it is replaced by
`Mathlib.Algebra.Field.Defs` (for `Field`). No definition was changed. -/
namespace GateAOriginalScalarComparison
variable {F : Type*} [Field F]

/-- Literal fixed-ell chart -j coordinate: tau^ell*z^j/r^j. -/
def chartUnit (ell j : ℕ) (r z tau : Fˣ) : Fˣ :=
  tau ^ ell * (z / r) ^ j

/-- Laurent form of ORIGINAL localEquation i, via the already proved forward
polynomial theorem; y=r/x. The square exponent is genuinely nonnegative. -/
def tauLaurent (i : ℤ) (r x : Fˣ) : Fˣ :=
  r ^ ((i + 1) ^ 2) * x ^ (-(2 * i + 1))

/-- Actual original coefficient evaluated in chart -j. -/
def tauAt (ell j : ℕ) (r z tau : Fˣ) : Fˣ :=
  tauLaurent (-(j : ℤ)) r (chartUnit ell j r z tau)

/-- Gaussian determined by ORIGINAL marked z, not replacement r. -/
def originalGaussian (ell j : ℕ) (z : Fˣ) : Fˣ :=
  z ^ (-((ell : ℤ) * (j : ℤ) ^ 2))

end GateAOriginalScalarComparison
