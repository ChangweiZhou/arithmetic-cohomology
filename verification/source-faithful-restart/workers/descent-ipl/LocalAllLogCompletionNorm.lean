/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import LocalClassFieldTheory.PadicField.Ramification
import Iut.Concrete.LocalConstruct.LogShell

/-!
# Narrow unit-ball and absolute-invariant lemmas for the original completion

The proof bodies in this file reuse the corresponding
Lana lemmas in Iut/Reconstruction/Local/LogVolumeLCFT.lean (Compare/Continuous)
and UnitIndex.lean (Absolute through q_eq_p_pow_f). The final cardinality
proof inlines the two-line q_eq_pow_f argument from the pinned LCF
PadicField/UnramifiedExistence.lean. Their namespace and imports are narrowed
so ordinary completion arithmetic does not rebuild the
unrelated group-reconstruction/cohomology development. All underlying fields,
scalar actions, valuations and spectral norms are the original definitions.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalAllLogCompletionNorm
open Iut.LocalConstruct PadicField NumberField IsLocalRing
open scoped Valued
set_option linter.unusedSectionVars false
section Ball
variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
section Compare

variable (hball : ∀ x : k, ‖x‖ ≤ 1 ↔ nrm p k x ≤ 1)
include hball

theorem norm_le_norm_iff (x y : k) : ‖x‖ ≤ ‖y‖ ↔ nrm p k x ≤ nrm p k y := by
  by_cases hy : y = 0
  · subst hy
    rw [norm_zero, map_zero, norm_le_zero_iff]
    constructor
    · rintro rfl; rw [map_zero]
    · intro h
      exact nrm_eq_zero_iff.1 (le_antisymm h (nrm_nonneg _))
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hy'' : 0 < nrm p k y := nrm_pos_iff.2 hy
    have h := hball (x / y)
    rw [norm_div, nrm_div, div_le_one hy', div_le_one hy''] at h
    exact h

theorem norm_lt_norm_iff (x y : k) : ‖x‖ < ‖y‖ ↔ nrm p k x < nrm p k y := by
  rw [← not_le, ← not_le, norm_le_norm_iff hball]

theorem norm_lt_one_iff' (x : k) : ‖x‖ < 1 ↔ nrm p k x < 1 := by
  have := norm_lt_norm_iff hball x 1
  rwa [norm_one, nrm_one] at this

end Compare

/-! ### The unit balls agree when `ℚ_p → k` is continuous -/

section Continuous

variable (hc : Continuous (algebraMap ℚ_[p] k))
include hc

theorem norm_algebraMap_le_one {a : ℚ_[p]} (ha : ‖a‖ ≤ 1) : ‖algebraMap ℚ_[p] k a‖ ≤ 1 := by
  set S : Set ℤ_[p] := {z | ‖algebraMap ℚ_[p] k (z : ℚ_[p])‖ ≤ 1}
  have hS : IsClosed S :=
    isClosed_le ((continuous_norm.comp hc).comp continuous_subtype_val) continuous_const
  have hN : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S := by
    rintro _ ⟨n, rfl⟩
    change ‖algebraMap ℚ_[p] k ((n : ℤ_[p]) : ℚ_[p])‖ ≤ 1
    rw [PadicInt.coe_natCast, map_natCast]
    exact IsUltrametricDist.norm_natCast_le_one k n
  have hall : S = Set.univ := by
    have h1 := hS.closure_subset_iff.2 hN
    rw [(PadicInt.denseRange_natCast (p := p)).closure_eq] at h1
    exact Set.eq_univ_of_univ_subset h1
  have : (⟨a, ha⟩ : ℤ_[p]) ∈ S := hall ▸ Set.mem_univ _
  exact this

/-- `‖x‖ ≤ 1` for the elements of `k` that are integral over `ℤ_p`. -/
theorem norm_le_one_of_nrm_le_one {x : k} (hx : nrm p k x ≤ 1) : ‖x‖ ≤ 1 := by
  replace hx := (nrm_le_one_iff_coeff (p := p) x).1 hx
  set f := minpoly ℚ_[p] x
  have hf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hroot : Polynomial.aeval x f = 0 := minpoly.aeval _ _
  by_contra! hx1
  have hdeg : 0 < f.natDegree := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
  have key : x ^ f.natDegree = -∑ i ∈ Finset.range f.natDegree,
      algebraMap ℚ_[p] k (f.coeff i) * x ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree,
      one_smul] at hroot
    simp only [Algebra.smul_def] at hroot
    linear_combination hroot
  have hlt : ‖∑ i ∈ Finset.range f.natDegree, algebraMap ℚ_[p] k (f.coeff i) * x ^ i‖ <
      ‖x‖ ^ f.natDegree := by
    have hpos : 0 ≤ ‖x‖ ^ (f.natDegree - 1) := pow_nonneg (norm_nonneg _) _
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hpos
      fun i hi => ?_) ?_
    · rw [norm_mul, norm_pow]
      calc ‖algebraMap ℚ_[p] k (f.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ i := by
            gcongr; exact norm_algebraMap_le_one hc (hx i)
        _ ≤ ‖x‖ ^ (f.natDegree - 1) := by
            rw [one_mul]
            exact pow_le_pow_right₀ hx1.le (by simp at hi; omega)
    · exact pow_lt_pow_right₀ hx1 (by omega)
  rw [← norm_pow, key, norm_neg] at hlt
  exact hlt.false

theorem norm_p_lt_one_of_continuous : ‖(p : k)‖ < 1 := by
  have hp1 : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have ht := (hc.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp1)
  rw [map_zero] at ht
  have ht' : Filter.Tendsto (fun n : ℕ => ‖(p : k)‖ ^ n) Filter.atTop (nhds 0) := by
    have := (continuous_norm.tendsto (0 : k)).comp ht
    rw [norm_zero] at this
    refine this.congr fun n => ?_
    simp [map_pow, norm_pow]
  by_contra! h
  have h1 : ∀ n : ℕ, 1 ≤ ‖(p : k)‖ ^ n := fun n => one_le_pow₀ h
  have := ge_of_tendsto' ht' h1
  linarith

/-- **The unit balls of the two norms agree** when `ℚ_p → k` is continuous. -/
theorem hball_of_continuous (x : k) : ‖x‖ ≤ 1 ↔ nrm p k x ≤ 1 := by
  refine ⟨fun hx => ?_, norm_le_one_of_nrm_le_one hc⟩
  by_contra! hx1
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx1; linarith
  have hy : nrm p k x⁻¹ < 1 := by
    rw [nrm_inv]; exact inv_lt_one_of_one_lt₀ hx1
  have hp0 : (0 : ℝ) < nrm p k (p : k) := by
    haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    exact nrm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hp0 hy
  have h1 : nrm p k (x⁻¹ ^ N / (p : k)) ≤ 1 := by
    rw [nrm_div, map_pow, div_le_one hp0]
    exact hN.le
  have h2 := norm_le_one_of_nrm_le_one hc h1
  have hpk := norm_p_lt_one_of_continuous hc
  have hp0' : (0 : ℝ) < ‖(p : k)‖ := by
    haveI : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[p] k).injective
    exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
  rw [norm_div, norm_pow, div_le_one hp0'] at h2
  have h3 : 1 ≤ ‖x⁻¹‖ := by
    rw [norm_inv]; exact one_le_inv₀ (norm_pos_iff.2 hx0) |>.2 hx
  have := one_le_pow₀ (n := N) h3
  linarith

end Continuous

end Ball
section Completion
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {w : FinitePlace K} (hw : residueChar w = p)
/-- Same statement and proof as Lana's hball_completionAt, with narrow imports. -/
theorem hball_completionAt :
    letI := padicAlgebra hw
    haveI : FiniteDimensional ℚ_[p] (completionAt K w) := finite_padicAlgebra hw
    ∀ x : completionAt K w, ‖x‖ ≤ 1 ↔ nrm p (completionAt K w) x ≤ 1 := by
  letI := padicAlgebra hw
  haveI : FiniteDimensional ℚ_[p] (completionAt K w) := finite_padicAlgebra hw
  exact hball_of_continuous (continuous_padicEmb hw)
end Completion
section Absolute
variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
theorem nrm_Qp (x : ℚ_[p]) : nrm p ℚ_[p] x = ‖x‖ := nrm_algebraMap (K := ℚ_[p]) x

variable (p) in
theorem v_p_Qp : v p ((p : ℚ_[p])) = 1 := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hπ := uniformizer_spec (p := p) (K := ℚ_[p])
  have hlt : ‖uniformizer p ℚ_[p]‖ < 1 := by
    rw [← nrm_Qp]; exact hπ.nrm_lt_one
  have hle : ‖uniformizer p ℚ_[p]‖ ≤ ‖(p : ℚ_[p])‖ := by
    have h := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (uniformizer p ℚ_[p]) (-1)).2
      (by simpa using hlt)
    rw [Padic.norm_p]; rwa [zpow_neg_one] at h
  have h1 : v p ((p : ℚ_[p])) ≤ 1 := by
    rw [← nrm_Qp, ← nrm_Qp, nrm_le_iff_v_le hπ.ne_zero hp0] at hle
    exact hle.trans_eq hπ
  have h2 : 0 < v p ((p : ℚ_[p])) := by
    rw [← nrm_lt_one_iff_v_pos hp0, nrm_Qp, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  omega

variable (p K) in
/-- `v_K(p) = e(K/ℚ_p)`. -/
theorem v_natCast_p_eq : v p ((p : K)) = e p ℚ_[p] K := by
  rw [show (p : K) = algebraMap ℚ_[p] K (p : ℚ_[p]) by simp, v_algebraMap, v_p_Qp, mul_one]

variable (p) in
theorem q_Qp : q p ℚ_[p] = p := by
  rw [q, Nat.card_congr ((ResidueField.mapEquiv (integersQpEquiv p)).trans
    (PadicInt.residueField (p := p))).toEquiv, Nat.card_zmod]

variable (p K) in
/-- `q = p ^ f`. -/
theorem q_eq_p_pow_f : q p K = p ^ f p ℚ_[p] K := by
  have h : q p K = q p ℚ_[p] ^ f p ℚ_[p] K := by
    haveI := finiteDimensional_tower (p := p) ℚ_[p] K
    exact Module.natCard_eq_pow_finrank
  rwa [q_Qp] at h


end Absolute
end Iut.SourceFaithful.LocalAllLogCompletionNorm
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_le_norm_iff
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_lt_norm_iff
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_lt_one_iff'
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_algebraMap_le_one
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_le_one_of_nrm_le_one
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.norm_p_lt_one_of_continuous
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.hball_of_continuous
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.hball_completionAt
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.nrm_Qp
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.v_p_Qp
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.v_natCast_p_eq
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.q_Qp
#print axioms Iut.SourceFaithful.LocalAllLogCompletionNorm.q_eq_p_pow_f
