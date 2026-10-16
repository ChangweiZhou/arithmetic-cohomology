module

public import RequestProject.Faltings.Calculus.SurfaceData
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — the Arakelov intersection pairing

§2. The pairing `(D, E)` on Arakelov divisors: symmetric bilinear
`Div × Div → ℝ`. Finite part `log(q_v)` times usual multiplicity;
infinite part `−ε_v·log G(D,E)`. We take the formal properties as the
definition; the analytic construction is the sibling track's business.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

/-- The Arakelov intersection pairing as an abstract symmetric bilinear form. -/
public structure CalcPairing (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  pair : Div → Div → ℝ
  symm : ∀ D E, pair D E = pair E D
  add_left : ∀ D₁ D₂ E, pair (D₁ + D₂) E = pair D₁ E + pair D₂ E
  smul_left : ∀ (r : ℝ) D E, pair (r • D) E = r * pair D E

variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (ip : CalcPairing Div)

public theorem CalcPairing.add_right (D E₁ E₂ : Div) :
    ip.pair D (E₁ + E₂) = ip.pair D E₁ + ip.pair D E₂ := by
  rw [ip.symm, ip.symm D E₁, ip.symm D E₂, ip.add_left]

public theorem CalcPairing.smul_right (r : ℝ) (D E : Div) :
    ip.pair D (r • E) = r * ip.pair D E := by
  rw [ip.symm, ip.symm D E, ip.smul_left]

public theorem CalcPairing.pair_zero_left (E : Div) : ip.pair 0 E = 0 := by
  have h := ip.add_left (0 : Div) 0 E
  simp at h; linarith

public theorem CalcPairing.pair_zero_right (D : Div) : ip.pair D 0 = 0 := by
  rw [ip.symm]; exact ip.pair_zero_left D

public theorem CalcPairing.pair_neg_left (D E : Div) :
    ip.pair (-D) E = -ip.pair D E := by
  have h := ip.add_left D (-D) E
  rw [add_neg_cancel] at h
  have z := ip.pair_zero_left E
  linarith

public theorem CalcPairing.pair_sub_left (D₁ D₂ E : Div) :
    ip.pair (D₁ - D₂) E = ip.pair D₁ E - ip.pair D₂ E := by
  rw [sub_eq_add_neg, ip.add_left, ip.pair_neg_left]; ring

/-- Bilinear expansion of `(D₁ + D₂, E₁ + E₂)`. -/
public theorem CalcPairing.pair_add_add (D₁ D₂ E₁ E₂ : Div) :
    ip.pair (D₁ + D₂) (E₁ + E₂)
      = ip.pair D₁ E₁ + ip.pair D₁ E₂ + ip.pair D₂ E₁ + ip.pair D₂ E₂ := by
  rw [ip.add_left, ip.add_right, ip.add_right]; ring

end ArithCoh.Faltings.Calculus.Formal
