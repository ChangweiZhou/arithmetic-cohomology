import ActualSourceLogShellTopology
import ActualNativeLogCompletionMarking

/-!
# The literal native source shell contains a genuine positive-radius ball

III1.1(i) and Remark1.2.2(i): I_k=(p*)^-1 log(O_k^x).
We derive full rank directly from the analytic logarithm series on the
ORIGINAL completion. The exact p* normalization is retained; no equality
with the differently normalized principal-shell construction is asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceLogShellFullRank

open NumberField Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualMonoanalyticIsometries
open ActualSourceInd2TensorAction ActualLocalFieldRealization
open ActualNativeLogCompletion ActualNativeLogCompletionMarking ActualGaloisUnits
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)
variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Fact (residueChar (finPart F v) = p) := ⟨hv.out.residueChar_finPart⟩
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

/-- The exact source scale is a genuine nonzero scalar. -/
theorem shellScalar_ne_zero : shellScalar p ≠ 0 := by
  unfold shellScalar
  split_ifs
  · norm_num
  · exact inv_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero)

set_option backward.isDefEq.respectTransparency false in
/-- Full rank uses an actual analytic neighborhood, without changing source normalization. -/
theorem sourceCompletionShell_contains_ball :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : completionAt F (finPart F v)) r ⊆
      sourceCompletionShell p L v := by
  let a : completionAt F (finPart F v) := algebraMap ℚ_[p] _ (shellScalar p)
  have ha : a ≠ 0 := by
    simpa only [map_zero] using (algebraMap ℚ_[p] (completionAt F (finPart F v))).injective.ne
      (shellScalar_ne_zero p)
  let bnd : completionAt F (finPart F v) := 2 * (p : ℕ)
  have h2p : bnd ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr p.property.ne_zero)
  refine ⟨‖a‖ * ‖bnd‖, mul_pos (norm_pos_iff.mpr ha) (norm_pos_iff.mpr h2p), ?_⟩
  intro x hx
  have hx' : ‖x‖ ≤ ‖a‖ * ‖bnd‖ := by simpa using hx
  have hax : ‖a⁻¹ * x‖ ≤ ‖bnd‖ := by
    rw [norm_mul, norm_inv]
    exact (mul_le_mul_of_nonneg_left hx' (inv_nonneg.mpr (norm_nonneg a))).trans_eq
      (inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ha) _)
  obtain ⟨b, hb, hlog⟩ := PadicLogVolume.exists_padicLog_eq p.property
    (norm_natCast_lt_one_completion hv.out.residueChar_finPart) hax
  have hu : ‖(1 + b : completionAt F (finPart F v)) - 1‖ < 1 := by
    simpa using hb.trans_lt (PadicLogVolume.norm_two_mul_lt_one
      (norm_natCast_lt_one_completion hv.out.residueChar_finPart))
  change completionEmbedding p (finPart F v) x ∈ shellScalar p •
    logUnitLattice p L (completionImage p (finPart F v)) ⊤
  refine ⟨completionEmbedding p (finPart F v) (PadicLogVolume.padicLog (1 + b)), ?_, ?_⟩
  · rw [← nativeLog_completion p (finPart F v) L (1 + b) hu, mem_logUnitLattice]
    exact completionPrincipalUnit_mem_invariantLattice p (finPart F v) (1 + b) hu
  · rw [hlog]
    have hm : shellScalar p • (a⁻¹ * x) = x := by
      change a * (a⁻¹ * x) = x
      exact mul_inv_cancel_left₀ ha x
    exact ((completionEmbedding p (finPart F v)).toLinearMap.map_smul
      (shellScalar p) (a⁻¹ * x)).symm.trans (congrArg
        (completionEmbedding p (finPart F v)).toLinearMap hm)

/-- Its genuine source integral structure is a neighborhood of zero. -/
theorem sourceCompletionShell_mem_nhds : sourceCompletionShell p L v ∈ nhds 0 := by
  obtain ⟨r, hr, hsub⟩ := sourceCompletionShell_contains_ball p L v
  exact Filter.mem_of_superset (Metric.closedBall_mem_nhds _ hr) hsub

end Iut.SourceFaithful.ActualSourceLogShellFullRank

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceLogShellFullRank.shellScalar_ne_zero
#print axioms Iut.SourceFaithful.ActualSourceLogShellFullRank.sourceCompletionShell_contains_ball
#print axioms Iut.SourceFaithful.ActualSourceLogShellFullRank.sourceCompletionShell_mem_nhds
