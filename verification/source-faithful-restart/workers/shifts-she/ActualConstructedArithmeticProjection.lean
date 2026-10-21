import LocalTemperedPathSection

/-!
The existing arithmetic-projection interface, inhabited by the original native
constant embedding and restriction. Both surjectivity fields are consequences
of constructed sections, not new inputs. This does not construct the theta class
or identify the source all-log family.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Iut.SourceFaithful.ActualConstructedArithmeticProjection
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaNativeConstants ActualOriginalThetaConstantRestriction
open ActualOriginalThetaConstructedMarkedPath LocalTemperedPathSection

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)

/-- The original arithmetic projection, with no path or lift premise. -/
def projection : ArithmeticProjection h27 D w := by
  have hsurj : Function.Surjective ((restriction h27 D w).comp (tempToEtale h27 D w)) := by
    obtain ⟨s, hs, hsection, hsurj⟩ := exists_original_arithmetic_section h27 D w htwo hw
      ⟨_, qroot_mem_rootFiber D htwo (D.V.sectFin w)⟩ 0
    exact hsurj
  exact ⟨nativeConstants h27 D w, restriction h27 D w,
    nativeConstants_preserves h27 D w, restriction_continuous h27 D w,
    restriction_surjective_of_bad h27 D w htwo hw, hsurj,
    restriction_isConstantRestriction h27 D w⟩

end Iut.SourceFaithful.ActualConstructedArithmeticProjection
#print axioms Iut.SourceFaithful.ActualConstructedArithmeticProjection.projection
