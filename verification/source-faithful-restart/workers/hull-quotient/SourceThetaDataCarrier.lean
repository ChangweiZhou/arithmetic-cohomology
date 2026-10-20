import Iut.Cor312.ThetaData.Basic
import Iut.Anabelian.CanLift

/-!
# The theta data indexed by the carried `[CanLift]` Proposition 2.7 witness

The source-faithful worker drafts were written when initial Θ-data were stated relative to
anabelian/tempered theories built from `h27 : AffOrbicurve.CanLift27`, so every definition
depending on `D` also took `h27` as its first explicit argument.  In the current interface
`Iut.InitialThetaData` no longer mentions `h27`.  To port the drafts without changing any
statement or call convention, `ThetaData h27` is the CURRENT `Iut.InitialThetaData`, reducibly,
with `h27` only as an index.  It adds no field, datum or hypothesis; every `D : ThetaData h27` is
literally an `Iut.InitialThetaData`.
-/

universe u

namespace Iut.SourceFaithful

/-- The current initial Θ-data, indexed by the carried (proof-irrelevant) `h27`. -/
abbrev ThetaData (_h27 : AffOrbicurve.CanLift27.{u}) : Type (u + 1) := Iut.InitialThetaData.{u}

end Iut.SourceFaithful
