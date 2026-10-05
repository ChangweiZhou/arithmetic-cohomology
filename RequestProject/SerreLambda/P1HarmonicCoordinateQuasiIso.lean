module

public import RequestProject.SerreLambda.P1HarmonicModelCoordinates

/-! Precise quasi-isomorphism witnesses for the original P¹ source and
target harmonic-coordinate aliases. Their sheaves and geometric comparison
isomorphisms are supplied explicitly before any determinant construction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

attribute [local irreducible] p1ModelHarmonicCoordinates p1ModelToHarmonicComplex

include hL in
/-- The original source harmonic coordinates are a quasi-isomorphism,
with precisely the identity-pushforward comparison used in their definition. -/
theorem p1SourceHarmonicCoordinates_isQuasiIso
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (PNTwist (𝓞 K) 1 n))) :
    IsQuasiIso (p1SourceHarmonicCoordinates K n M) := by
  dsimp only [p1SourceHarmonicCoordinates]
  exact p1ModelHarmonicCoordinates_isQuasiIso K (PNTwist (𝓞 K) 1 n) hL n
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app (PNTwist (𝓞 K) 1 n)) M

/-- The original target harmonic coordinates are a quasi-isomorphism,
with precisely the independently normalized complementary-twist comparison. -/
theorem p1TargetHarmonicCoordinates_isQuasiIso
    (N : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation (p1SerreLCICurve K).toProjectiveFlatRelativeCurve
        (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL))) :
    IsQuasiIso (p1TargetHarmonicCoordinates K n hL N) := by
  dsimp only [p1TargetHarmonicCoordinates]
  exact p1ModelHarmonicCoordinates_isQuasiIso K
    (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (arithmeticSerreTarget_locallyRankOne
      (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) (-n - 2)
    ((Scheme.Modules.pushforwardId (space (𝓞 K) 1)).app
      (arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) ≪≫
        p1SerreTargetTwistIso K n hL) N

end ArithCoh.SerreLambda
