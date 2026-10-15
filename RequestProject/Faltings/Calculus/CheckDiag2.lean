module
public import RequestProject.Faltings.Calculus.ArakelovSetup
namespace ArithCoh.Faltings.Calculus
variable {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (X : Formal.ArithmeticSurface)
variable (S : Formal.ArakelovSetup X Div)
example (a b : Div) : S.pair S.omega (a + b) = S.pair S.omega a + S.pair S.omega b :=
  S.add_right S.omega a b
end ArithCoh.Faltings.Calculus
