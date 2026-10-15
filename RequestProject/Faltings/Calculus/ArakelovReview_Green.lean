module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — archimedean local data

The infinite-place data: Arakelov's Green function (as the pairing
`−log G_v`), the weights `ε_v`, and the infinite-fibre degree.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]

/-- §2: Arakelov's Green function at the infinite places, as the pairing
    `greenLog v D E = −log G_v(D,E)`: symmetric and bilinear (the paper
    extends `G` from points to divisors by linearity). -/
public structure GreenSystem where
  greenLog : Pl → Div → Div → ℝ
  symm : ∀ v D E, greenLog v D E = greenLog v E D
  add_left : ∀ v D₁ D₂ E,
    greenLog v (D₁ + D₂) E = greenLog v D₁ E + greenLog v D₂ E
  smul_left : ∀ v (r : ℝ) D E, greenLog v (r • D) E = r * greenLog v D E

/-- §2: `ε_v = 1` for `K_v = ℝ`, `= 2` for `K_v = ℂ`. -/
public structure EpsilonData where
  eps : Pl → ℝ
  pos : ∀ v, 0 < eps v

/-- §2: pairing of the infinite fibre against a finite divisor, via the
    archimedean degree contribution; linear in the divisor argument. -/
public structure FibreDegree where
  fibDeg : Pl → Div → ℝ
  add : ∀ v D₁ D₂, fibDeg v (D₁ + D₂) = fibDeg v D₁ + fibDeg v D₂
  smul : ∀ v (r : ℝ) D, fibDeg v (r • D) = r * fibDeg v D

end ArithCoh.Faltings.Calculus
