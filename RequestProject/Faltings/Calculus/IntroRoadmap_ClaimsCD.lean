module

public import RequestProject.Faltings.Calculus.IntroRoadmap_Inputs

/-!
# Faltings "Calculus on Arithmetic Surfaces" — §1 claims (c) Noether, (d) positivity of ω_X

Precise `Prop` statements of the paper's claims (c) and (d) (§1, p. 387),
over the named inputs of `IntroRoadmap_Inputs.lean`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable (X : ArithmeticSurface)
variable (Div : Type) [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- §1(c), Noether's formula (§6): `12·deg(p_*ω_X) = (ω_X, ω_X) + δ`. -/
public def ClaimNoether (nd : NoetherData X Div) : Prop :=
  12 * nd.hodgeDeg = S.pair S.omega S.omega + nd.disc

/-- §1(c): the discriminant term is a nonnegative function of the
"distance to the discriminant locus" on complex moduli space — "We cannot
give an explicit formula for this distance (except for elliptic curves),
and therefore the properties of this function deserve further study." -/
public def ClaimDiscDistance (nd : NoetherData X Div) : Prop :=
  ∃ f : ℝ → ℝ, nd.disc = f nd.distToDisc ∧ ∀ t, 0 ≤ t → 0 ≤ f t

/-- §1(d): positivity of the relative dualizing sheaf `ω_X`
("shown by the classical methods, and by using a Minkowski argument"). -/
public def ClaimOmegaPos : Prop :=
  0 ≤ S.pair S.omega S.omega

end ArithCoh.Faltings.Calculus.Formal
