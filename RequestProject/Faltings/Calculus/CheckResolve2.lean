module
public import RequestProject.Faltings.Calculus.ArakelovSetup
namespace ArithCoh.Faltings.Calculus
variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (ip : Formal.CalcPairing Div)
#check @Formal.CalcPairing.add_right
#check (Formal.CalcPairing.add_right ip : Div → Div → Div → ℝ)
example (D E₁ E₂ : Div) : ip.pair D (E₁ + E₂) = ip.pair D E₁ + ip.pair D E₂ :=
  Formal.CalcPairing.add_right ip D E₁ E₂
end ArithCoh.Faltings.Calculus
