import ActualMonoanalyticIsometries

/-!
# Compactness of the actual source logarithmic lattice

This is the original log(image of invariant PREQUOTIENT units), not a
containing maximal order or a substituted principal-unit shell. The exact
finite-stage range theorem and the native analytic stage continuity prove
compactness directly. The scoped input is NativeLogarithm, not any bound
on a Theta-output family.
-/

noncomputable section
namespace Iut.SourceFaithful.ActualNativeLogLattice

open ActualGaloisUnits ActualLocalUnitSystem ActualTautologicalLogFrobenioid
open ActualMonoanalyticIsometries

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Exact identification with the genuine compact open-subgroup stage. -/
theorem stageLog_range (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K))) :
    Set.range (fun u : StageUnits p K (openFixedStage p K H hH) =>
      L.log (Additive.ofMul (quotientMap p (unitEmbedding p K _ u)))) =
      logUnitLattice p L K H := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [mem_logUnitLattice, ← openFixedStage_range p K H hH]
    exact ⟨stageQuotientMap p K _ u, rfl⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rw [← openFixedStage_range p K H hH] at hu
    obtain ⟨v, hv⟩ := hu
    induction v using QuotientGroup.induction_on with
    | H v =>
      refine ⟨v, ?_⟩
      exact congrArg (fun z => L.log (Additive.ofMul z)) hv

/-- Whole source lattice compactness, without a principal-shell replacement. -/
theorem logUnitLattice_isCompact [FiniteDimensional ℚ_[p] K]
    (H : Subgroup (GK p K)) (hH : IsOpen (H : Set (GK p K))) :
    IsCompact (logUnitLattice p L K H) := by
  rw [← stageLog_range p L K H hH]
  exact isCompact_range (L.stage_continuous K (openFixedStage p K H hH))

end Iut.SourceFaithful.ActualNativeLogLattice
