import GateBFullKappaSolLocalization

/-! Continuity for the actual change of rational base, without treating the
local completion as algebraic over the global field. Finite target bases pull
back to finitely many stabilizers in the native algebraic closure. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v w z
namespace Iut.SourceFaithful.GateBRationalRestrictionTopology
open scoped Topology
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyOriginalFunctionClosure GateBFullRationalRestriction

private theorem continuous_restriction {F : Type u} {G : Type v} {K : Type w} {Ω : Type z}
    [Field F] [Field G] [Field K] [Field Ω] [Algebra F G] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] (i : G →+* Ω)
    (r : (Ω ≃ₐ[K] Ω) →* (G ≃ₐ[F] G))
    (hv : ∀ σ x, i (r σ x) = σ (i x)) : Continuous r := by
  classical
  letI : Algebra.IsIntegral K Ω := Algebra.IsAlgebraic.isIntegral
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one,krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L,hL,hN⟩ := hN
  letI : FiniteDimensional F L := hL
  let b := Module.finBasis F L
  let U : Set (Ω ≃ₐ[K] Ω) := ⋂ j, {σ | σ (i (L.val (b j))) = i (L.val (b j))}
  have hU : IsOpen U := isOpen_iInter_of_finite fun j =>
    stabilizer_isOpen_of_isIntegral (i (L.val (b j)))
  refine Filter.mem_of_superset (hU.mem_nhds ?_) ?_
  · simp only [U,Set.mem_iInter,Set.mem_setOf_eq]
    intro j
    rfl
  · intro σ hσ
    apply hN
    change r σ ∈ L.fixingSubgroup
    rw [IntermediateField.mem_fixingSubgroup_iff]
    have he : (r σ).toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap := by
      apply b.ext
      intro j
      apply i.injective
      change i (r σ (L.val (b j))) = i (L.val (b j))
      rw [hv]
      exact Set.mem_iInter.mp hσ j
    intro x hx
    exact LinearMap.congr_fun he ⟨x,hx⟩

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27

/-- Genuine native→global rational restriction is continuous for the two actual
Krull topologies, even though their coefficient fields are different. -/
theorem rationalRestriction_continuous : Continuous (rationalRestrictionHom h27 D S w) :=
  continuous_restriction (sourceClosureValue h27 D S w)
    (rationalRestrictionHom h27 D S w) (rationalRestriction_value h27 D S w)

/-- The exact κ-sol quotient arrow is continuous as well. -/
theorem kappaSolLocalization_continuous
    (c : ActualOriginalAllLogDiagramVerticesCoric.CoarseCoordinate h27 D S) :
    Continuous (GateBFullKappaSolLocalization.nativeKappaSolLocalization h27 D S c w) := by
  exact QuotientGroup.continuous_mk.comp (rationalRestriction_continuous h27 D S w)

end Iut.SourceFaithful.GateBRationalRestrictionTopology
#print axioms Iut.SourceFaithful.GateBRationalRestrictionTopology.rationalRestriction_continuous

#print axioms Iut.SourceFaithful.GateBRationalRestrictionTopology.kappaSolLocalization_continuous
