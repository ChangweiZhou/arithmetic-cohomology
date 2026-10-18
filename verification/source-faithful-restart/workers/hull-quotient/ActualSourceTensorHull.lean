import ActualSourceLogShellFullRank
import Iut.Concrete.LocalConstruct.Hull

/-!
# Actual hulls of the native source tensor integral structures

III3.2(ii), III3.11(i)(a), III Remark3.9.5(i).
The LITERAL native unit-log tensor span is bounded and contains a nonzero
Qp-scalar multiple of the genuine tensor order. Hence it is a compact open
positive-Haar region and has an actual least holomorphic hull. No original
Theta-output admissibility or Ind3 bound is assumed here.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualSourceTensorHull

open NumberField Module MeasureTheory Filter Topology Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualSourceInd2TensorAction
open ActualSourceLogShellTopology ActualSourceLogShellFullRank
open scoped Pointwise

variable {F : Type u} [Field F] [NumberField F]
variable (p : Nat.Primes) (L : NativeLogarithm p)

section Factor
variable (v : Place F) [hv : Fact (IsOver F p v)]
local instance : Algebra ℚ_[p] (completionAt F (finPart F v)) :=
  padicAlgebra hv.out.residueChar_finPart

/-- A genuine p-power sends the actual completion's integers into the native shell. -/
theorem exists_scaled_integer_subset_source :
    ∃ n : ℕ, ∀ x : completionAt F (finPart F v), ‖x‖ ≤ 1 →
      (p : ℚ_[p]) ^ n • x ∈ sourceCompletionShell p L v := by
  obtain ⟨r, hr, hsub⟩ := sourceCompletionShell_contains_ball p L v
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr
    (norm_natCast_lt_one_completion hv.out.residueChar_finPart)
  refine ⟨n, fun x hx => hsub ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖algebraMap ℚ_[p] (completionAt F (finPart F v)) ((p : ℚ_[p]) ^ n) * x‖ ≤ r
  rw [map_pow, map_natCast, norm_mul, norm_pow]
  exact ((mul_le_of_le_one_right (by positivity) hx).trans hn.le)

end Factor

section Tensor
variable {ι : Type} [Fintype ι] (c : ι → Place F)
variable [hc : ∀ j, Fact (IsOver F p (c j))]
local instance factorPadic (j : ι) : Algebra ℚ_[p] (completionAt F (finPart F (c j))) :=
  padicAlgebra (hc j).out.residueChar_finPart

/-- The source span contains an actual nonzero scaled tensor order; it is full rank. -/
theorem exists_scaled_order_subset_source :
    ∃ s : ℚ_[p], s ≠ 0 ∧ s • order p c ⊆ sourceTensorShell p L c := by
  classical
  choose n hn using fun j => exists_scaled_integer_subset_source p L (c j)
  let s : ℚ_[p] := ∏ j, (p : ℚ_[p]) ^ (n j)
  have hs : s ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ =>
    pow_ne_zero _ (Nat.cast_ne_zero.mpr p.property.ne_zero)
  refine ⟨s, hs, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    let b : ∀ j, sourceFactorShell p L (c j) := fun j =>
      ⟨factorMk p (c j) ((p : ℚ_[p]) ^ (n j) • (a j).val),
        ⟨_, hn j (a j).val (a j).property, rfl⟩⟩
    have hb : (fun j => (b j : Factor F p (c j))) =
        fun j => (p : ℚ_[p]) ^ (n j) • factorMk p (c j) (a j).val := by
      funext j
      letI := padicAlgebra (hc j).out.residueChar_finPart
      exact (factorMkₗ p (c j) (hc j).out).map_smul _ _
    have ht := (PiTensorProduct.tprod ℚ_[p] (s := fun j => Factor F p (c j))).map_smul_univ
      (fun j => (p : ℚ_[p]) ^ (n j)) (fun j => factorMk p (c j) (a j).val)
    have hm : PiTensorProduct.tprod ℚ_[p] (fun j => (b j : Factor F p (c j))) =
        s • tprodIntegral p c a := by rw [hb]; exact ht
    change s • tprodIntegral p c a ∈ sourceTensorShell p L c
    exact hm ▸ (Submodule.subset_span ⟨b, rfl⟩ :
      PiTensorProduct.tprod ℚ_[p] (fun j => (b j : Factor F p (c j))) ∈ sourceTensorShell p L c)
  | zero =>
    change s • (0 : Tensor F (.finite p) c) ∈ sourceTensorShell p L c
    rw [smul_zero]
    exact (sourceTensorShell p L c).zero_mem
  | add x y _ _ hx hy =>
    change s • (x + y) ∈ sourceTensorShell p L c
    exact (smul_add s x y).symm ▸ (sourceTensorShell p L c).add_mem hx hy
  | smul r x _ hx =>
    change s • (r • x) ∈ sourceTensorShell p L c
    exact (smul_comm s r x).symm ▸ (sourceTensorShell p L c).smul_mem r hx

/-- The literal native tensor span is a genuine neighborhood of zero. -/
theorem sourceTensorShell_mem_nhds :
    (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ∈ nhds 0 := by
  obtain ⟨s, hs, hsub⟩ := exists_scaled_order_subset_source p L c
  exact Filter.mem_of_superset ((set_smul_mem_nhds_zero_iff hs).mpr
    ((isOpen_order p c).mem_nhds (orderSubmodule p c).zero_mem)) hsub

/-- It is open in the actual finite-dimensional tensor packet topology. -/
theorem sourceTensorShell_isOpen :
    IsOpen (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) :=
  AddSubgroup.isOpen_of_mem_nhds (sourceTensorShell p L c).toAddSubgroup
    (sourceTensorShell_mem_nhds p L c)

/-- It is closed by its actual additive-subgroup structure, not by replacing the shell. -/
theorem sourceTensorShell_isClosed :
    IsClosed (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) :=
  AddSubgroup.isClosed_of_isOpen (sourceTensorShell p L c).toAddSubgroup
    (sourceTensorShell_isOpen p L c)

/-- Actual compactness now follows from the checked native bound and closedness. -/
theorem sourceTensorShell_isCompact :
    IsCompact (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) :=
  Metric.isCompact_of_isClosed_isBounded (sourceTensorShell_isClosed p L c)
    (sourceTensorShell_isBounded p L c)

/-- A checked admissible source integral region, with genuine positive finite Haar measure. -/
theorem sourceTensorShell_admissible :
    (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ∈ admissible (.finite p) c := by
  have hne : (sourceTensorShell p L c : Set (Tensor F (.finite p) c)).Nonempty :=
    ⟨0, (sourceTensorShell p L c).zero_mem⟩
  exact ⟨hne, sourceTensorShell_closure_isCompact p L c,
    (sourceTensorShell_isClosed p L c).measurableSet,
    (sourceTensorShell_isOpen p L c).measure_pos _ hne,
    (sourceTensorShell_isCompact p L c).measure_lt_top⟩

/-- An actual least holomorphic hull of the ORIGINAL native source tensor structure. -/
theorem sourceTensorShell_exists_leastHull :
    ∃ a : (Tensor F (.finite p) c)ˣ,
      (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ⊆ (a : Tensor F (.finite p) c) • integral p c ∧
      ∀ b : (Tensor F (.finite p) c)ˣ,
        (sourceTensorShell p L c : Set (Tensor F (.finite p) c)) ⊆ (b : Tensor F (.finite p) c) • integral p c →
        (a : Tensor F (.finite p) c) • integral p c ⊆ (b : Tensor F (.finite p) c) • integral p c := by
  obtain ⟨a, ha, hsub, hleast⟩ := exists_leastHull_finite p c (sourceTensorShell_admissible p L c)
  obtain ⟨a, rfl⟩ := ha
  exact ⟨a, hsub, fun b hb => hleast b b.isUnit hb⟩

end Tensor
end Iut.SourceFaithful.ActualSourceTensorHull

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.exists_scaled_integer_subset_source
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.factorPadic
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.exists_scaled_order_subset_source
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_mem_nhds
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_isOpen
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_isClosed
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_isCompact
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_admissible
#print axioms Iut.SourceFaithful.ActualSourceTensorHull.sourceTensorShell_exists_leastHull
