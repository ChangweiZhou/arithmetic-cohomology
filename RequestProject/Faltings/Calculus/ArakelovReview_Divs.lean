module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Faltings "Calculus on Arithmetic Surfaces" §2 — Arakelov divisors

§2 of the paper (p. 389). An **Arakelov divisor** is `D = Df + D∞` where `Df`
is a Weil divisor on `X` and `D∞ = Σ_{v ∈ S∞} r_v F_v` is a formal real linear
combination of the infinite fibres. We access the components via `.1`
(finite part) and `.2` (infinite coefficients).
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]

/-- §2: an Arakelov divisor `D = Df + D∞`. -/
public abbrev ArakelovDivisor := Div × (Pl → ℝ)

@[simp] public theorem arakelov_add_fst (D E : ArakelovDivisor Div Pl) :
    (D + E).1 = D.1 + E.1 := rfl

@[simp] public theorem arakelov_add_snd (D E : ArakelovDivisor Div Pl) :
    (D + E).2 = D.2 + E.2 := rfl

@[simp] public theorem arakelov_smul_fst (r : ℝ) (D : ArakelovDivisor Div Pl) :
    (r • D).1 = r • D.1 := rfl

@[simp] public theorem arakelov_smul_snd (r : ℝ) (D : ArakelovDivisor Div Pl) :
    (r • D).2 = r • D.2 := rfl

end ArithCoh.Faltings.Calculus
