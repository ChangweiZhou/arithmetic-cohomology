module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.NormNum

/-! Narrow source-preserving extraction of the existing scalar heat/zeta interface.
The generic definitions and proofs are unchanged. A distinct namespace avoids
colliding with the existing geometric interface, whose large dependency graph
is deliberately not imported here. No expansion, spectrum or continuation is
postulated for the torus; concrete producers must supply every record field. -/

@[expose] public noncomputable section

open Set Filter
open scoped Topology

namespace ArithCoh.Jorgenson.ForwardHeatZeta

variable {ι : Type*}

def spectralTrace (eigenvalue : ι → ℝ) (t : ℝ) : ℝ :=
  ∑' i, Real.exp (-t * eigenvalue i)

/-- Quantitative facts proved independently of a heat expansion. -/
structure SpectralControl (eigenvalue : ι → ℝ) where
  eigenvalue_nonneg : ∀ i, 0 ≤ eigenvalue i
  heat_summable : ∀ t : ℝ, 0 < t → Summable (fun i => Real.exp (-t * eigenvalue i))
  time : ℝ
  time_pos : 0 < time
  growth : ℝ
  growth_nonneg : 0 ≤ growth
  trace_le : ∀ t : ℝ, 0 < t → t ≤ time → spectralTrace eigenvalue t ≤ growth / t

def ZeroIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i = 0}
def PositiveIndex (eigenvalue : ι → ℝ) := {i : ι // eigenvalue i ≠ 0}

theorem SpectralControl.positive_eigenvalue {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (i : PositiveIndex eigenvalue) :
    0 < eigenvalue i.val :=
  lt_of_le_of_ne (S.eigenvalue_nonneg i.val) (Ne.symm i.property)

theorem SpectralControl.zeroIndex_finite {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) : Finite (ZeroIndex eigenvalue) := by
  have hs := (S.heat_summable 1 (by norm_num)).subtype {i | eigenvalue i = 0}
  have hconst : Summable (fun _ : ZeroIndex eigenvalue => (1 : ℝ)) := by
    convert hs using 1
    funext i
    simp only [Function.comp_apply,i.property,mul_zero,Real.exp_zero]
  exact Finite.of_summable_const (by norm_num : (0 : ℝ) < 1) hconst

theorem SpectralControl.positive_heat_summable {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    Summable (fun i : PositiveIndex eigenvalue => Real.exp (-t * eigenvalue i.val)) :=
  (S.heat_summable t ht).subtype {i | eigenvalue i ≠ 0}

theorem SpectralControl.trace_nonneg {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) (t : ℝ) : 0 ≤ spectralTrace eigenvalue t :=
  tsum_nonneg (fun _ => (Real.exp_pos _).le)

theorem SpectralControl.trace_eq_zeroModes_add_positive {eigenvalue : ι → ℝ}
    (S : SpectralControl eigenvalue) {t : ℝ} (ht : 0 < t) :
    spectralTrace eigenvalue t = (Nat.card (ZeroIndex eigenvalue) : ℝ) +
      ∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val) := by
  classical
  letI : Finite (ZeroIndex eigenvalue) := S.zeroIndex_finite
  letI : Fintype (ZeroIndex eigenvalue) := Fintype.ofFinite _
  have hzero (i : ZeroIndex eigenvalue) : Real.exp (-t * eigenvalue i.val) = 1 := by
    rw [i.property,mul_zero,Real.exp_zero]
  have hsumzero : (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      (Nat.card (ZeroIndex eigenvalue) : ℝ) := by
    simp only [hzero,tsum_fintype,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card]
  have hsplit := (S.heat_summable t ht).tsum_subtype_add_tsum_subtype_compl
    {i | eigenvalue i = 0}
  change (∑' i : ZeroIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) +
    (∑' i : PositiveIndex eigenvalue, Real.exp (-t * eigenvalue i.val)) =
      spectralTrace eigenvalue t at hsplit
  rw [hsumzero] at hsplit
  exact hsplit.symm

/-- The precise remaining two-term expansion obligation. The coefficient
`constantTerm` is the coefficient of t^0, not the coefficient of t^1. -/
structure TwoTermExpansion (eigenvalue : ι → ℝ) where
  leading : ℝ
  constantTerm : ℝ
  exponent : ℝ
  exponent_pos : 0 < exponent
  time : ℝ
  time_pos : 0 < time
  errorConstant : ℝ
  errorConstant_nonneg : 0 ≤ errorConstant
  remainder : ∀ t : ℝ, 0 < t → t ≤ time →
    |spectralTrace eigenvalue t - leading / t - constantTerm| ≤
      errorConstant * t ^ exponent

/-- Continuation is an explicit further analytic obligation. It refers to
the whole positive spectrum and the actual constant term of the expansion.
Different degrees may have different index types, eigenvalues and data. -/
structure ZetaContinuation {eigenvalue : ι → ℝ} (S : SpectralControl eigenvalue)
    (E : TwoTermExpansion eigenvalue) where
  zeta : ℂ → ℂ
  dirichlet_summable : ∀ s : ℂ, 1 < s.re →
    Summable (fun i : PositiveIndex eigenvalue => (eigenvalue i.val : ℂ) ^ (-s))
  zeta_eq_tsum : ∀ s : ℂ, 1 < s.re →
    zeta s = ∑' i : PositiveIndex eigenvalue, (eigenvalue i.val : ℂ) ^ (-s)
  differentiable_zero : DifferentiableAt ℂ zeta 0
  zero_value : zeta 0 = ((E.constantTerm - (Nat.card (ZeroIndex eigenvalue) : ℝ)) : ℂ)
  pole_one : Tendsto (fun s : ℂ => (s-1) * zeta s) (𝓝[≠] 1) (𝓝 (E.leading : ℂ))

end ArithCoh.Jorgenson.ForwardHeatZeta
