import LocalSourceBindingGraphPoints

/-!
# A constructed arithmetic section on the same original graph cover

This uses the original constructed rational residue and tempered endpoint
path through the already checked generic section. Compactness then puts
that SAME section into the graph kernel. It does not assume a graph lift,
an arithmetic section, a root torsor, or a theta evaluation.

The extra doubled-cover marking remains separate: this theorem has domain
`PiY`, not an arbitrary subgroup called the doubled cover.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalSourceBindingGraphArithmetic

open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaConstantRestriction
open LocalTemperedPathSection LocalSourceBindingGraphPoints

variable (h27 : AffOrbicurve.CanLift27.{0})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (htwo : Iut.TwoTorsionRational D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ)

include htwo hw z j in
/-- Continuous arithmetic section and surjectivity on the ORIGINAL graph
cover, without an endpoint-path or lift premise. All maps to constants
are precisely the original native restriction and comparison maps. -/
theorem exists_original_graph_arithmetic_section (C : GraphCharacter h27 D w) :
    ∃ s : GK h27 D w →* PiY h27 D w C,
      Continuous s ∧
      (((restriction h27 D w).comp
          ((tempToEtale h27 D w).comp C.character.ker.subtype)).comp s) =
        MonoidHom.id _ ∧
      Function.Surjective ((restriction h27 D w).comp
        ((tempToEtale h27 D w).comp C.character.ker.subtype)) := by
  obtain ⟨s, hs, hsection, -⟩ :=
    exists_original_arithmetic_section h27 D w htwo hw z j
  let sY := graphLift h27 D w C s hs
  have hright : (((restriction h27 D w).comp
      ((tempToEtale h27 D w).comp C.character.ker.subtype)).comp sY) =
      MonoidHom.id _ := by
    apply MonoidHom.ext
    intro sigma
    change restriction h27 D w (tempToEtale h27 D w (s sigma)) = sigma
    exact congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hsection
  refine ⟨sY, graphLift_continuous h27 D w C s hs, hright, ?_⟩
  intro sigma
  exact ⟨sY sigma,
    congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hright⟩

end Iut.SourceFaithful.LocalSourceBindingGraphArithmetic

#print axioms Iut.SourceFaithful.LocalSourceBindingGraphArithmetic.exists_original_graph_arithmetic_section
