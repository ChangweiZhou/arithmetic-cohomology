/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import LocalAllLogCompletionNorm
import LocalClassFieldTheory.PadicField.FieldNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact canonical finite valuation, narrow analytic prerequisites

Exact selected proof port of Iut/Reconstruction/Local/PadicValued.lean through
completeSpace_padicValued, with only its imports/namespace narrowed. Actual
fields, Qp scalar action, normalized valuation vZ and its EXACT spectral norm
are unchanged. This avoids unrelated monoanalytic/CFT/Brauer reconstruction
when constructing the native analytic logarithm. UNVERIFIED draft.
-/
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeValued

open PadicField
open scoped Valued NNReal WithZero

set_option linter.unusedSectionVars false

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

open Classical in
variable (p K) in
/-- The normalised valuation `x ↦ exp(−v(x))` with values in `ℤᵐ⁰`. -/
def vZ : Valuation K ℤᵐ⁰ where
  toFun x := if x = 0 then 0 else ((Multiplicative.ofAdd (-(v p x)) : Multiplicative ℤ) : ℤᵐ⁰)
  map_zero' := if_pos rfl
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, v_mul hx hy, ← WithZero.coe_mul,
      ← ofAdd_add, neg_add]
  map_add_le_max' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    by_cases hxy : x + y = 0
    · simp [hxy]
    rw [if_neg hxy, if_neg hx, if_neg hy, le_max_iff, WithZero.coe_le_coe, WithZero.coe_le_coe,
      Multiplicative.ofAdd_le, Multiplicative.ofAdd_le, neg_le_neg_iff, neg_le_neg_iff]
    rcases le_total (nrm p K y) (nrm p K x) with h | h
    · left
      have h1 : nrm p K (x + y) ≤ nrm p K x := (nrm_add_le_max x y).trans (max_le le_rfl h)
      exact (nrm_le_iff_v_le hxy hx).1 h1
    · right
      have h1 : nrm p K (x + y) ≤ nrm p K y := (nrm_add_le_max x y).trans (max_le h le_rfl)
      exact (nrm_le_iff_v_le hxy hy).1 h1

theorem vZ_apply {x : K} (hx : x ≠ 0) :
    vZ p K x = ((Multiplicative.ofAdd (-(v p x)) : Multiplicative ℤ) : ℤᵐ⁰) := by
  classical
  exact if_neg hx

variable (p K) in
/-- The base `‖π‖⁻¹ > 1` of the norm. -/
def nrmBase : ℝ≥0 := ⟨(nrm p K (uniformizer p K))⁻¹, inv_nonneg.2 (nrm_nonneg _)⟩

theorem nrm_uniformizer_pos : 0 < nrm p K (uniformizer p K) :=
  nrm_pos_iff.2 (uniformizer_spec (p := p) (K := K)).ne_zero

theorem nrm_uniformizer_lt_one : nrm p K (uniformizer p K) < 1 :=
  (nrm_lt_one_iff_v_pos (uniformizer_spec (p := p) (K := K)).ne_zero).2
    (by rw [uniformizer_spec (p := p) (K := K)]; exact one_pos)

theorem one_lt_nrmBase : 1 < nrmBase p K := by
  change (1 : ℝ) < (nrm p K (uniformizer p K))⁻¹
  exact one_lt_inv₀ nrm_uniformizer_pos |>.2 nrm_uniformizer_lt_one

variable (p K) in
/-- **The canonical `Valued K ℤᵐ⁰` structure** of a finite extension of `ℚ_p`. -/
@[implicit_reducible]
def padicValued : Valued K ℤᵐ⁰ := Valued.mk' (vZ p K)

variable (p K) in
/-- Its rank-one structure, normalised so that the norm is the spectral norm. -/
@[implicit_reducible]
def padicRankOne :
    letI := padicValued p K
    Valuation.RankOne (Valued.v : Valuation K ℤᵐ⁰) :=
  letI := padicValued p K
  { hom' := (WithZeroMulInt.toNNReal (one_lt_nrmBase (p := p) (K := K)).ne_zero).comp
      MonoidWithZeroHom.ValueGroup₀.embedding
    strictMono' := (WithZeroMulInt.toNNReal_strictMono one_lt_nrmBase).comp
      MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
    exists_val_nontrivial := by
      refine ⟨uniformizer p K, ?_, ?_⟩
      · change vZ p K _ ≠ 0
        rw [vZ_apply (uniformizer_spec (p := p) (K := K)).ne_zero]
        exact WithZero.coe_ne_zero
      · change vZ p K _ ≠ 1
        rw [vZ_apply (uniformizer_spec (p := p) (K := K)).ne_zero, uniformizer_spec,
          ← WithZero.coe_one,
          Ne, WithZero.coe_inj]
        decide }

/-- **The norm of the canonical valuation is the spectral norm.** -/
theorem norm_padicValued (x : K) :
    letI := padicValued p K
    letI := padicRankOne p K
    ‖x‖ = nrm p K x := by
  letI := padicValued p K
  letI := padicRankOne p K
  by_cases hx : x = 0
  · simp [hx]
  rw [Valued.toNormedField.norm_def]
  change ((WithZeroMulInt.toNNReal (one_lt_nrmBase (p := p) (K := K)).ne_zero
    (MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict x)) : ℝ≥0) : ℝ) = _
  rw [Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
  change ((WithZeroMulInt.toNNReal _ (vZ p K x) : ℝ≥0) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by rw [vZ_apply hx]; exact WithZero.coe_ne_zero)]
  simp only [vZ_apply hx, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow]
  rw [nrm_eq_nrm_uniformizer_zpow uniformizer_spec hx]
  change ((nrm p K (uniformizer p K))⁻¹ : ℝ) ^ (-v p x) = _
  rw [inv_zpow', neg_neg]

theorem completeSpace_of_dist_eq {X : Type*} (m₁ m₂ : PseudoMetricSpace X)
    (h : ∀ x y, m₁.dist x y = m₂.dist x y) [hc : @CompleteSpace X m₂.toUniformSpace] :
    @CompleteSpace X m₁.toUniformSpace := by
  have : m₁ = m₂ := PseudoMetricSpace.ext (by ext x y; exact h x y)
  subst this
  exact hc

/-- **The canonical valuation is complete.** -/
theorem completeSpace_padicValued :
    letI := padicValued p K
    CompleteSpace K := by
  letI := padicValued p K
  letI := padicRankOne p K
  letI N₁ : NormedField K := Valued.toNormedField K ℤᵐ⁰
  have hd : ∀ x y : K, dist x y = nrm p K (x - y) := fun x y => by
    rw [dist_eq_norm]; exact norm_padicValued (x - y)
  haveI hc := spectralNorm.completeSpace ℚ_[p] K
  exact completeSpace_of_dist_eq N₁.toPseudoMetricSpace
    (spectralNorm.normedField ℚ_[p] K).toPseudoMetricSpace (fun x y => (hd x y).trans rfl)

end


end Iut.SourceFaithful.LocalSourceAssemblyNativeValued

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeValued.norm_padicValued
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeValued.completeSpace_padicValued
