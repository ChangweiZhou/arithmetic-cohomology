module

public import RequestProject.SerreLambda.P1CanonicalAugmentationNormalization
public import RequestProject.SerreLambda.P1HarmonicCoordinateQuasiIso
public import RequestProject.SerreLambda.IntegralDualDeterminantCoherence
public import RequestProject.SerreLambda.P1DeterminantRetraction

/-! The final algebraic reduction from the concrete P¹ harmonic trace square
to integral line normalization. This helper is deliberately conditional on
that square and is not the unconditional P¹ canonical regression. Every map
in its statement is already fixed by original geometric coordinates. -/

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

attribute [local irreducible] commonCechFiniteModel arithmeticSerreTarget
  arithmeticSerreTargetFiniteModel
  arithmeticS3BSerreTwoTermComparison arithmeticSerreLambdaChosenModels
  p1AugmentationFiniteTrace twoTermDetTransport integralDualDeterminant

set_option maxHeartbeats 1000000 in
/-- A proved literal finite harmonic square fixes the actual canonical line
map with scalar +1 in the original residue coordinates. No map is an input;
this is the isolated algebraic step, not a replacement for proving the square. -/
theorem p1CanonicalSerreLambda_harmonic_of_trace_homotopy
    (p0 : IntegralDeterminantData (𝓞 K) K (M).P0)
    (p1 : IntegralDeterminantData (𝓞 K) K (M).P1)
    (q0 : IntegralDeterminantData (𝓞 K) K (N).P0)
    (q1 : IntegralDeterminantData (𝓞 K) K (N).P1)
    (hp0 : IntegralDeterminantData (𝓞 K) K (H0sub (𝓞 K) 1 n))
    (hp1 : IntegralDeterminantData (𝓞 K) K (HNsub (𝓞 K) 1 n))
    (hq0 : IntegralDeterminantData (𝓞 K) K (H0sub (𝓞 K) 1 (-n - 2)))
    (hq1 : IntegralDeterminantData (𝓞 K) K (HNsub (𝓞 K) 1 (-n - 2)))
    (H : TwoTermHomotopy
      (arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
      ((dualHom (p1SourceHarmonicCoordinates K n M)).comp
        ((p1HarmonicTrace (𝓞 K) n).hom.comp (p1TargetHarmonicCoordinates K n hL N)))) :
    ((arithmeticSerreLambdaChosenModels (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n)
      hL p0 p1 q0 q1).trans
      (twoTermDetTransport q0 q1 hq0 hq1 (p1TargetHarmonicCoordinates K n hL N)
        (p1TargetHarmonicCoordinates_isQuasiIso K n hL N))).trans
      (twoTermDetTransport hq0 hq1 hp1.dual hp0.dual
        (p1HarmonicTrace (𝓞 K) n).hom (p1HarmonicTrace (𝓞 K) n).isQuasiIso) =
    (twoTermDetTransport p0 p1 hp0 hp1 (p1SourceHarmonicCoordinates K n M)
      (p1SourceHarmonicCoordinates_isQuasiIso K n hL M)).trans
      (lambdaReversalDualRaw hp0.lattice hp1.lattice) := by
  trace "P1HDet: proof start"
  let a := p1SourceHarmonicCoordinates K n M
  let b := p1TargetHarmonicCoordinates K n hL N
  let t := (p1HarmonicTrace (𝓞 K) n).hom
  have ha : IsQuasiIso a := p1SourceHarmonicCoordinates_isQuasiIso K n hL M
  have hb : IsQuasiIso b := p1TargetHarmonicCoordinates_isQuasiIso K n hL N
  have ht : IsQuasiIso t := (p1HarmonicTrace (𝓞 K) n).isQuasiIso
  have hda := dualHom_isQuasiIso a ha
  have hcan := arithmeticS3BSerreTwoTermComparison_isQuasiIso
    (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL
  let r := twoTermDetTransport hp1.dual hp0.dual p1.dual p0.dual (dualHom a) hda
  let S := arithmeticSerreLambdaChosenModels (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL p0 p1 q0 q1
  trace "P1HDet: coordinate witnesses ready"
  have hs0 := twoTermDetTransport_homotopy q0 q1 p1.dual p0.dual
    (f := arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (g := (dualHom a).comp (t.comp b)) H hcan (hda.comp (ht.comp hb))
  have hcomp1 := twoTermDetTransport_comp q0 q1 hq0 hq1 hp1.dual hp0.dual b t hb ht
  have hcomp2 := twoTermDetTransport_comp q0 q1 hp1.dual hp0.dual p1.dual p0.dual
    (t.comp b) (dualHom a) (ht.comp hb) hda
  have hs := (congrArg (fun e => e.trans r) hcomp1.symm).trans
    (hcomp2.symm.trans hs0)
  trace "P1HDet: trace composition ready"
  have hc0 := p1CanonicalSerreLambda_augmentation_normalization K n hL p0 p1 q0 q1
  have haug := twoTermDetTransport_homotopy q0 q1 p1.dual p0.dual
    (f := arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL)
    (g := p1AugmentationFiniteTrace K n hL)
    (p1CanonicalFiniteTrace_augmentation K n hL).some hcan
    (p1AugmentationFiniteTrace_isQuasiIso K n hL)
  have hc := (congrArg (fun e => S.trans e) haug.symm).trans hc0
  trace "P1HDet: canonical transport ready"
  have hd0 : ((twoTermDetTransport p0 p1 hp0 hp1 a ha).trans
      (integralDualDeterminant hp0 hp1
        (0 : H0sub (𝓞 K) 1 n →ₗ[𝓞 K] HNsub (𝓞 K) 1 n))).trans r =
      integralDualDeterminant p0 p1 (M).d := by
    dsimp only [r]
    unfold twoTermDetTransport
    simpa only [p1HarmonicDifferential] using
      (integralDualDeterminant_naturality_with_sections p0 p1 hp0 hp1 a ha
        (chooseIntegralConeSection a ha) (chooseIntegralConeSection (dualHom a) hda))
  have hzero : integralDualDeterminant hp0 hp1
      (0 : H0sub (𝓞 K) 1 n →ₗ[𝓞 K] HNsub (𝓞 K) 1 n) =
      lambdaReversalDualRaw hp0.lattice hp1.lattice :=
    integralDualDeterminant_zero hp0 hp1
  have hd := (congrArg (fun e =>
    ((twoTermDetTransport p0 p1 hp0 hp1 a ha).trans e).trans r) hzero.symm).trans hd0
  trace "P1HDet: dual determinant ready"
  have hfinal := p1LinearEquiv_trace_factor_cancel S
    (twoTermDetTransport q0 q1 hq0 hq1 b hb)
    (twoTermDetTransport hq0 hq1 hp1.dual hp0.dual t ht)
    (twoTermDetTransport p0 p1 hp0 hp1 a ha)
    (lambdaReversalDualRaw hp0.lattice hp1.lattice) r
    (twoTermDetTransport q0 q1 p1.dual p0.dual
      (arithmeticS3BSerreTwoTermComparison (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL) hcan)
    (integralDualDeterminant p0 p1 (M).d) hs hc hd
  trace "P1HDet: final cancellation bound"
  exact hfinal

end ArithCoh.SerreLambda
