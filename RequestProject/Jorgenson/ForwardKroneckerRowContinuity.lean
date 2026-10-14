module

public import RequestProject.Jorgenson.ForwardKroneckerRowSeriesDomination
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Original Kronecker row continuity at s = 1

The spectral row is the genuine real function
  f_{m,s}(x) = (m^2+x^2)^{-s}
already defined in ForwardKroneckerActualRowDomination.

This file proves the missing two successive limiting operations:
* For fixed m>=1, the actual row SUM and half-line INTEGRAL are
  continuous as s approaches one within s>=3/4, using a single
  integrable comparison function f_{m,3/4}.
* The sum over all positive m is continuous at one by Tannery's
  dominated-convergence theorem and the previously constructed
  summable m^{-3/2} majorant.

No target limit, Epstein finite part, zeta value or eta constant is
supplied as a hypothesis. This is an uncompiled Lean proof candidate;
no Lean compilation or CI was requested or performed.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardKronecker

/-- Uniform domination for the ACTUAL row kernel, including arbitrary
x. This holds on the whole half-line s>=3/4. -/
theorem actualRealRowKernel_le_fixedExponent (m x s : ℝ)
    (hm : 1 ≤ m) (hs : (3 : ℝ) / 4 ≤ s) :
    actualRealRowKernel m s x ≤
      actualRealRowKernel m ((3 : ℝ) / 4) x := by
  have hm2 : (1 : ℝ) ≤ m ^ 2 := by
    nlinarith [sq_nonneg (m - 1)]
  have hd : (1 : ℝ) ≤ m ^ 2 + x ^ 2 := by
    nlinarith [sq_nonneg x]
  have hpos : (0 : ℝ) < 1 / (m ^ 2 + x ^ 2) := by positivity
  have hle : (1 / (m ^ 2 + x ^ 2) : ℝ) ≤ 1 := by
    calc
      _ ≤ 1 / (1 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hd
      _ = 1 := by norm_num
  unfold actualRealRowKernel
  exact Real.rpow_le_rpow_of_exponent_ge hpos hle hs

/-- Pointwise continuous dependence of the real row on its exponent,
including every x, not merely the x=0 mode. -/
theorem actualRealRowKernel_tendsto_one (m x : ℝ)
    (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ => actualRealRowKernel m s x)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (actualRealRowKernel m 1 x)) := by
  have hb : (1 / (m ^ 2 + x ^ 2) : ℝ) ≠ 0 := by
    have hmpos : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one hm
    positivity
  have hc : ContinuousAt (fun s : ℝ => actualRealRowKernel m s x) 1 := by
    simpa only [actualRealRowKernel] using
      (Real.continuousAt_const_rpow
        (a := 1 / (m ^ 2 + x ^ 2)) (b := 1) hb)
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

/-- Tannery at the INNER, positive-integer row-index level.
The dominating summable function is the actual s=3/4 row. -/
theorem actualRealRowSum_tendsto_one (m : ℝ) (hm : 1 ≤ m) :
    Tendsto
      (fun s : ℝ => ∑' n : ℕ,
        actualRealRowKernel m s ((n : ℝ) + 1))
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (∑' n : ℕ, actualRealRowKernel m 1 ((n : ℝ) + 1))) := by
  have hbase := actualRealRowKernel_summable m ((3 : ℝ) / 4) hm
    (by norm_num : (1 / 2 : ℝ) < 3 / 4)
  have hshift : Summable
      (fun n : ℕ => actualRealRowKernel m ((3 : ℝ) / 4) ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      ((summable_nat_add_iff 1).mpr hbase)
  have hb :
      ∀ᶠ s in (𝓝[Ici ((3 : ℝ) / 4)] 1), ∀ n : ℕ,
      ‖actualRealRowKernel m s ((n : ℝ) + 1)‖ ≤
        actualRealRowKernel m ((3 : ℝ) / 4) ((n : ℝ) + 1) := by
    filter_upwards [self_mem_nhdsWithin] with s hs n
    rw [Real.norm_eq_abs,
      abs_of_nonneg (actualRealRowKernel_nonneg m s ((n : ℝ) + 1))]
    exact actualRealRowKernel_le_fixedExponent m ((n : ℝ) + 1) s hm hs
  exact tendsto_tsum_of_dominated_convergence hshift
    (fun n => actualRealRowKernel_tendsto_one m ((n : ℝ) + 1) hm) hb

/-- Genuine dominated convergence of the continuous continuum row
integral. We use the same f_{m,3/4} integrable majorant as for the
discrete row, instead of assuming continuity of a Gamma factor. -/
theorem actualRealRowHalfIntegral_tendsto_one
    (m : ℝ) (hm : 1 ≤ m) :
    Tendsto
      (fun s : ℝ => ∫ x : ℝ in Ioi 0, actualRealRowKernel m s x)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (∫ x : ℝ in Ioi 0, actualRealRowKernel m 1 x)) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  have hi : Integrable (actualRealRowKernel m ((3 : ℝ) / 4)) ν :=
    (actualRealRowKernel_integrable m ((3 : ℝ) / 4) hm
      (by norm_num : (1 / 2 : ℝ) < 3 / 4)).integrableOn
  have hmeas :
      ∀ᶠ s in (𝓝[Ici ((3 : ℝ) / 4)] 1),
        AEStronglyMeasurable (actualRealRowKernel m s) ν := by
    apply Filter.Eventually.of_forall
    intro s
    have h : Measurable (actualRealRowKernel m s) := by
      unfold actualRealRowKernel
      fun_prop
    exact h.aestronglyMeasurable
  have hb :
      ∀ᶠ s in (𝓝[Ici ((3 : ℝ) / 4)] 1),
        ∀ᵐ x ∂ν, ‖actualRealRowKernel m s x‖ ≤
          actualRealRowKernel m ((3 : ℝ) / 4) x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact Filter.Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (actualRealRowKernel_nonneg m s x)]
      exact actualRealRowKernel_le_fixedExponent m x s hm hs)
  have hlim :
      ∀ᵐ x ∂ν, Tendsto (fun s : ℝ => actualRealRowKernel m s x)
        (𝓝[Ici ((3 : ℝ) / 4)] 1)
        (𝓝 (actualRealRowKernel m 1 x)) :=
    Filter.Eventually.of_forall
      (fun x => actualRealRowKernel_tendsto_one m x hm)
  exact tendsto_integral_filter_of_dominated_convergence
    (μ := ν) (actualRealRowKernel m ((3 : ℝ) / 4)) hmeas hb hi hlim

/-- The full genuine real row residual, not an assumed regularized
value, is continuous as the exponent approaches one. -/
theorem actualRealRowResidual_tendsto_one (m : ℝ) (hm : 1 ≤ m) :
    Tendsto (fun s : ℝ => actualRealRowResidual m s)
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (actualRealRowResidual m 1)) := by
  have hzero := actualRealRowKernel_tendsto_one m 0 hm
  have hsum := actualRealRowSum_tendsto_one m hm
  have hint := actualRealRowHalfIntegral_tendsto_one m hm
  simpa only [actualRealRowResidual, Nat.cast_add, Nat.cast_one] using
    (hzero.add (tendsto_const_nhds.mul hsum)).sub
      (tendsto_const_nhds.mul hint)

/-- **The genuine sum over all positive spectral rows is continuous at
one.** This removes the entire row-limit interchange cut:
neither the row limit nor the outer infinite sum is supplied as data. -/
theorem actualSquareKroneckerRemainder_tendsto_one :
    Tendsto actualSquareKroneckerRemainder
      (𝓝[Ici ((3 : ℝ) / 4)] 1)
      (𝓝 (actualSquareKroneckerRemainder 1)) := by
  have hb :
      ∀ᶠ s in (𝓝[Ici ((3 : ℝ) / 4)] 1), ∀ n : ℕ,
      ‖actualRealRowResidual ((n : ℝ) + 1) s‖ ≤
        1 / ((n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
    filter_upwards [self_mem_nhdsWithin] with s hs n
    rw [Real.norm_eq_abs]
    exact actualRealRowResidual_majorant ((n : ℝ) + 1) s
      (by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith) hs
  have ht :
      Tendsto
        (fun s : ℝ => ∑' n : ℕ,
          actualRealRowResidual ((n : ℝ) + 1) s)
        (𝓝[Ici ((3 : ℝ) / 4)] 1)
        (𝓝 (∑' n : ℕ,
          actualRealRowResidual ((n : ℝ) + 1) 1)) :=
    tendsto_tsum_of_dominated_convergence
      actualKronecker_majorant_summable
      (fun n => actualRealRowResidual_tendsto_one
        ((n : ℝ) + 1) (by
          have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith)) hb
  simpa only [actualSquareKroneckerRemainder] using
    (tendsto_const_nhds.mul ht)

end ArithCoh.Jorgenson.ForwardKronecker
