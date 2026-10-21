import GateBOriginalLocalValues

/-! The original underlined source is a scheme: its EXISTING cover to the
original unquotiented X_K forces its sign flag to be false. -/
noncomputable section
universe u
namespace Iut.SourceFaithful.GateBOriginalLocalScheme
open Iut.Anabelian AffOrbicurve GateBOriginalLocalValues

private theorem mult_of_false {k : Type u} [Field k] [CharZero k]
    (X : Orbicurve k) (h : X.pm = false)
    (q : Ideal (Genuine.realize X.E X.level X.M X.pm).A) :
    (Genuine.realize X.E X.level X.M X.pm).mult q = 1 := by
  cases X with | @mk E hE l M pm =>
  cases pm
  · rfl
  · contradiction

open NumberField ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields
variable (h27 : CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : FinitePlace (WholeField D))
include h27

theorem originalLocal_pm_false : (localCurve h27 D w).pm = false := by
  change D.orb.XKu.pm = false
  cases h : D.orb.XKu.pm
  · rfl
  · have he := D.orb.XKu_to_XK.pm_le h
    change false = true at he
    contradiction

/-- Every actual local-source stabilizer is trivial, not merely those at
selected points. -/
theorem originalLocal_mult_one
    (q : Ideal (Genuine.realize (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm).A) :
    (Genuine.realize (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M (localCurve h27 D w).pm).mult q = 1 :=
  mult_of_false _ (originalLocal_pm_false h27 D w) q

end Iut.SourceFaithful.GateBOriginalLocalScheme
#print axioms Iut.SourceFaithful.GateBOriginalLocalScheme.originalLocal_mult_one
