module
public import RequestProject.Faltings.Calculus.ZetaFunctions_Defs
namespace ArithCoh.Faltings.Calculus
variable (X : Formal.ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (Pl : Type) [Fintype Pl]
variable (C : ClassDecomp X Div Pl)
#check @C.add_right
#check (C.add_right : Div → Div → Div → ℝ)
