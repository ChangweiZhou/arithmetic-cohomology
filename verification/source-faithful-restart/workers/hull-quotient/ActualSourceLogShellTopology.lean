import ActualSourceInd2TensorAction
import ActualNativeLogLattice
import Iut.Concrete.LocalConstruct.LogShell

/-!
# Geometry of the literal source logarithmic shells

III1.1(i), III Remark1.2.2(i), III3.1.1(i), III3.2(ii).
Compactness is derived from the actual native log of prequotient invariant
units, retaining EXACT p*=p (odd) and4(p=2). No equality to the primary
2p-normalized principal-log model is assumed. The tensor shell below is
bounded by actual tensor basis coordinates, so its closure is compact.
The original full Theta family remains to be constructed.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceLogShellTopology

open NumberField Module Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualMonoanalyticIsometries
open ActualSourceInd2TensorAction ActualLocalFieldRealization ActualNativeLogLattice
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)

section Factor
variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart
local instance : Module.Finite ℚ_[p] (completionAt F (finPart F v)) :=
  finite_padicAlgebra hv.out.residueChar_finPart
local instance : ContinuousSMul ℚ_[p] (completionAt F (finPart F v)) :=
  continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb hv.out.residueChar_finPart)

/-- The LITERAL source shell is compact, by genuine finite-stage units and native log. -/
theorem sourceCompletionShell_isCompact : IsCompact (sourceCompletionShell p L v) := by
  letI := completionImage_finite p (finPart F v)
  have hlog := logUnitLattice_isCompact p L (completionImage p (finPart F v)) ⊤ isOpen_univ
  have hscaled : IsCompact (shellScalar p • logUnitLattice p L
      (completionImage p (finPart F v)) ⊤) :=
    hlog.image (continuous_const_smul (shellScalar p))
  exact ((completionEmbedding p (finPart F v)).toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.mpr (completionEmbedding_injective p (finPart F v)))).isCompact_preimage hscaled

/-- Original completion coordinates in the actual tensor-factor basis. -/
def factorCoordinates : completionAt F (finPart F v) →ₗ[ℚ_[p]]
    (Fin (Module.finrank ℚ_[p] (Factor F p v)) → ℚ_[p]) :=
  (Module.finBasis ℚ_[p] (Factor F p v)).equivFun.toLinearMap.comp
    (completionAlgEquivFactor p v hv.out).toLinearMap

/-- Native shell coordinates are bounded directly, with no replacement shell. -/
theorem exists_sourceFactor_coord_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ sourceFactorShell p L v,
      ∀ k, ‖(Module.finBasis ℚ_[p] (Factor F p v)).repr x k‖ ≤ C := by
  have hc := (sourceCompletionShell_isCompact p L v).image
    (factorCoordinates p v).continuous_of_finiteDimensional
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ k
  have h := hC _ ⟨x, hx, rfl⟩
  have he : factorCoordinates p v x =
      (Module.finBasis ℚ_[p] (Factor F p v)).equivFun (factorMk p v x) := rfl
  rw [he] at h
  exact (norm_le_pi_norm _ k).trans (h.trans (le_max_left _ _))

end Factor

section Tensor
variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ j, Fact (IsOver F p (c j))]

/-- A single bound for the actual elementary tensors of source shell elements. -/
theorem exists_sourceTensorGenerator_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ∀ j, sourceFactorShell p L (c j),
      ‖PiTensorProduct.tprod ℚ_[p] (fun j => (a j : Factor F p (c j)))‖ ≤ M := by
  choose C hC0 hC using fun j => exists_sourceFactor_coord_bound p L (c j)
  refine ⟨∏ j, C j, Finset.prod_nonneg fun j _ => hC0 j, ?_⟩
  intro a
  change ‖(packetBasis (RationalPlace.finite p) c).equivFun
    (PiTensorProduct.tprod ℚ_[p] fun j => (a j : Factor F p (c j)))‖ ≤ _
  rw [pi_norm_le_iff_of_nonneg (Finset.prod_nonneg fun j _ => hC0 j)]
  intro k
  rw [Module.Basis.equivFun_apply]
  unfold packetBasis
  rw [Basis.piTensorProduct_repr_tprod_apply, norm_prod]
  exact Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => hC j _ (a j).property _

/-- The actual tensor Zp-span is bounded; no Ind3/all-output bound is smuggled in. -/
theorem sourceTensorShell_isBounded :
    Bornology.IsBounded (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) := by
  obtain ⟨M, hM0, hM⟩ := exists_sourceTensorGenerator_bound p L c
  apply Metric.isBounded_closedBall.subset
    (t := Metric.closedBall (0 : Tensor F (.finite p) c) M)
  apply span_subset_closedBall_of_forall_norm_le p c _ M hM0
  rintro _ ⟨a, rfl⟩
  exact hM a

/-- Relative compactness of the literal source tensor integral structure. -/
theorem sourceTensorShell_closure_isCompact :
    IsCompact (closure (sourceTensorShell p L c : Set (Tensor F (.finite p) c))) :=
  (sourceTensorShell_isBounded p L c).isCompact_closure

end Tensor
end Iut.SourceFaithful.ActualSourceLogShellTopology

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.sourceCompletionShell_isCompact
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.factorCoordinates
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.exists_sourceFactor_coord_bound
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.exists_sourceTensorGenerator_bound
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.sourceTensorShell_isBounded
#print axioms Iut.SourceFaithful.ActualSourceLogShellTopology.sourceTensorShell_closure_isCompact
