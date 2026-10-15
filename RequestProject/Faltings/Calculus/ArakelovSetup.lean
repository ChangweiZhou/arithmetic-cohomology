module

public import RequestProject.Faltings.Calculus.CalcPairing
public import Mathlib.Tactic.Linarith

/-!
# Formal track — degree map and the relative dualizing sheaf

§2. The degree of an Arakelov divisor (via intersection against a fibre),
linear in the divisor. `omega` is the relative dualizing sheaf `ω_X`
as an Arakelov divisor (with its canonical admissible metric).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

/-- Degree + canonical divisor packaged with the pairing. -/
public structure ArakelovSetup (X : ArithmeticSurface) (Div : Type)
    [AddCommGroup Div] [Module ℝ Div] extends CalcPairing Div where
  deg : Div → ℝ
  deg_add : ∀ D₁ D₂, deg (D₁ + D₂) = deg D₁ + deg D₂
  deg_smul : ∀ (r : ℝ) D, deg (r • D) = r * deg D
  omega : Div

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

public theorem ArakelovSetup.deg_zero : S.deg 0 = 0 := by
  have h := S.deg_add (0 : Div) 0; simp at h; linarith

public theorem ArakelovSetup.deg_neg (D : Div) : S.deg (-D) = -S.deg D := by
  have h := S.deg_add D (-D); rw [add_neg_cancel, S.deg_zero] at h; linarith

public theorem ArakelovSetup.deg_sub (D₁ D₂ : Div) :
    S.deg (D₁ - D₂) = S.deg D₁ - S.deg D₂ := by
  rw [sub_eq_add_neg, S.deg_add, S.deg_neg]; ring

/-- The Riemann–Roch target `χ(𝒪(D)) = deg D + 1 − g` (Theorem 1 ii). -/
@[expose] public def ArakelovSetup.eulerCharRR (D : Div) : ℝ :=
  S.deg D + 1 - (X.genus : ℝ)

public theorem ArakelovSetup.eulerCharRR_zero :
    S.eulerCharRR (0 : Div) = 1 - (X.genus : ℝ) := by
  rw [ArakelovSetup.eulerCharRR, S.deg_zero, zero_add]

end ArithCoh.Faltings.Calculus.Formal
