module

public import RequestProject.SerreLambda.P1CanonicalHarmonicTrace
public import RequestProject.SerreLambda.P1HarmonicDeterminantReduction

/-! Unconditional source statement of the actual canonical P¹/O(n)
integral Serre normalization. Both harmonic coordinate maps are defined by
original model augmentations, actual sheaf comparisons and original Laurent
projection. The trace square is proved from the original geometric transpose
and residue, then consumed below; it is not a premise of this theorem.

This source and its new dependency chain require the shared guarded compiler
checks before this regression can be reported as accepted. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (K : Type) [Field K] [NumberField K] (n : ℤ)
  (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

local notation "M" => commonCechFiniteModel
  (ArithCoh.RelativeCanonical.LCIProjectiveFlatRelativeCurve.toProjectiveFlatRelativeCurve (p1SerreLCICurve K))
  (PNTwist (𝓞 K) 1 n) hL
local notation "N" => arithmeticSerreTargetFiniteModel (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL

/-- The actual canonical integral Serre map has scalar exactly +1 in the
original complementary monomial/residue coordinates, for every integer twist.
This is an equality of actual integral line maps, prior to Picard classes. -/
theorem p1CanonicalSerreLambda_harmonic_normalization
    (p0 : IntegralDeterminantData (𝓞 K) K (M).P0)
    (p1 : IntegralDeterminantData (𝓞 K) K (M).P1)
    (q0 : IntegralDeterminantData (𝓞 K) K (N).P0)
    (q1 : IntegralDeterminantData (𝓞 K) K (N).P1)
    (hp0 : IntegralDeterminantData (𝓞 K) K (H0sub (𝓞 K) 1 n))
    (hp1 : IntegralDeterminantData (𝓞 K) K (HNsub (𝓞 K) 1 n))
    (hq0 : IntegralDeterminantData (𝓞 K) K (H0sub (𝓞 K) 1 (-n - 2)))
    (hq1 : IntegralDeterminantData (𝓞 K) K (HNsub (𝓞 K) 1 (-n - 2))) :
    ((arithmeticSerreLambdaChosenModels (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)
      hL p0 p1 q0 q1).trans
      (twoTermDetTransport q0 q1 hq0 hq1 (p1TargetHarmonicCoordinates K n hL N)
        (p1TargetHarmonicCoordinates_isQuasiIso K n hL N))).trans
      (twoTermDetTransport hq0 hq1 hp1.dual hp0.dual
        (p1HarmonicTrace (𝓞 K) n).hom (p1HarmonicTrace (𝓞 K) n).isQuasiIso) =
    (twoTermDetTransport p0 p1 hp0 hp1 (p1SourceHarmonicCoordinates K n M)
      (p1SourceHarmonicCoordinates_isQuasiIso K n hL M)).trans
      (lambdaReversalDualRaw hp0.lattice hp1.lattice) :=
  p1CanonicalSerreLambda_harmonic_of_trace_homotopy K n hL
    p0 p1 q0 q1 hp0 hp1 hq0 hq1 (p1CanonicalFiniteTrace_harmonic K n hL).some

end ArithCoh.SerreLambda
