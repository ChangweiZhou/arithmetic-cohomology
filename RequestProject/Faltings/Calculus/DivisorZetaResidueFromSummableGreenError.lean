module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Tactic

@[expose] public section

/-!
# Faltings 1984, p.421: the missing RESIDUE TRANSFER criterion

A major logical risk in the previous reverse Z07 argument was
conflating Green <= Epstein termwise MAJORANTS with equality of
positive pole residues. A one-sided inequality CANNOT transport
a positive residue: zero is bounded above by a positive pole.

This file proves a genuinely useful stronger implication instead.

Index by the SAME actual K-unit orbits. Suppose two fixed-class
series, Green(s)=Σ_f G_s(f) and Epstein(s)=Σ_f E_s(f), are
summable for s in a punctured right neighborhood of sigma.
Assume a SINGLE nonnegative SUMMABLE sequence M(f) bounds
the termwise Green/Epstein discrepancy

    |G_s(f)-E_s(f)| <= M(f)

UNIFORMLY IN s near sigma.

Then the WHOLE series discrepancy is bounded by Σ_f M(f),
which is a real finite constant. Its product with s-sigma
tends to zero. Consequently a genuine positive simple
right-hand pole of the Epstein series transfers with
EXACTLY THE SAME residue to the Green series.

We derive the total-series bound by Mathlib's norm-tsum
inequality, not an assumption `hErrorTotal` about the
zeta function. Nor is any residue inequality assumed.

The decisive original-geometry obligation is the uniform
summable termwise discrepancy on true balanced unit orbits.
This is MUCH STRONGER than the previously constructed
one-sided Green-to-Epstein upper bound and is NOT already
proved in the Faltings project.

This file does not manufacture meromorphic continuation:
right-hand positive residue and complex meromorphic
extension are DIFFERENT targets, and only the first
is concluded here. WIP, uncompiled.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Filter Topology
open scoped Topology BigOperators

namespace ArithCoh.Faltings.Calculus

/-- Source-specific sufficient criterion for transferring a positive
Epstein residue to Faltings's Green-weighted fixed-class divisor series.

The hypotheses are INDIVIDUAL-ORBIT error domination and the
Epstein residue (to be obtained from Poisson/Mellin). No premise
directly bounds the whole Green zeta series or assumes its
residue or analytic continuation. -/
theorem fixedClass_green_residue_of_summable_Epstein_error
    {Orbit : Type*}
    (green epstein : ℝ → Orbit → ℝ)
    (majorant : Orbit → ℝ) (sigma rho delta : ℝ)
    (hrho : 0 < rho) (hdelta : 0 < delta)
    (hMajorantSummable : Summable majorant)
    (hMajorantNonneg : ∀ q, 0 ≤ majorant q)
    (hSeriesSummable : ∀ s, sigma < s →
      s < sigma + delta →
      Summable (green s) ∧ Summable (epstein s))
    (hTermError : ∀ s, sigma < s →
      s < sigma + delta → ∀ q,
      |green s q - epstein s q| ≤ majorant q)
    (hEpsteinPole : Tendsto (fun s : ℝ =>
        (s - sigma) * ∑' q : Orbit, epstein s q)
      (𝓝[>] sigma) (𝓝 rho)) :
    Tendsto (fun s : ℝ =>
      (s - sigma) * ∑' q : Orbit, green s q)
      (𝓝[>] sigma) (𝓝 rho) := by
  let C : ℝ := ∑' q : Orbit, majorant q
  have hGlobalError (s : ℝ) (hs : sigma < s)
      (hsδ : s < sigma + delta) :
      |(∑' q : Orbit, green s q) -
        (∑' q : Orbit, epstein s q)| ≤ C := by
    obtain ⟨hg, he⟩ := hSeriesSummable s hs hsδ
    have hDifferenceNorm : Summable (fun q : Orbit =>
        |green s q - epstein s q|) :=
      hMajorantSummable.of_nonneg_of_le
        (fun _ => abs_nonneg _) (hTermError s hs hsδ)
    calc
      |(∑' q, green s q) - (∑' q, epstein s q)| =
          |∑' q : Orbit, (green s q - epstein s q)| := by
        rw [hg.tsum_sub he]
      _ ≤ ∑' q : Orbit, |green s q - epstein s q| := by
        have hNorm : Summable (fun q : Orbit => ‖green s q - epstein s q‖) := by
          simpa only [Real.norm_eq_abs] using hDifferenceNorm
        simpa only [Real.norm_eq_abs] using
          (norm_tsum_le_tsum_norm (f := fun q : Orbit => green s q - epstein s q) hNorm)
      _ ≤ C :=
        hDifferenceNorm.tsum_le_tsum
          (hTermError s hs hsδ) hMajorantSummable
  have hShift : Tendsto (fun s : ℝ => s - sigma)
      (𝓝[>] sigma) (𝓝 (0:ℝ)) := by
    have h : Tendsto (fun s : ℝ => s-sigma) (𝓝 sigma) (𝓝 (sigma-sigma)) :=
      ((tendsto_id : Tendsto (fun s : ℝ => s)
        (𝓝 sigma) (𝓝 sigma)).sub tendsto_const_nhds)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hBoundZero : Tendsto (fun s : ℝ => (s-sigma)*C)
      (𝓝[>] sigma) (𝓝 (0:ℝ)) := by
    simpa using hShift.mul_const C
  have hEventually :
      ∀ᶠ s : ℝ in (𝓝[>] sigma),
      |(s-sigma)*
          ((∑' q : Orbit, green s q) -
           (∑' q : Orbit, epstein s q))| ≤
        (s-sigma)*C := by
    filter_upwards
      [Ioo_mem_nhdsGT (by linarith : sigma < sigma+delta)]
      with s hs
    have hnonneg : 0 ≤ s-sigma := sub_nonneg.mpr hs.1.le
    rw [abs_mul, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_left
      (hGlobalError s hs.1 hs.2) hnonneg
  have hDiffZero : Tendsto (fun s : ℝ =>
      (s-sigma)*((∑' q : Orbit, green s q) -
        (∑' q : Orbit, epstein s q)))
      (𝓝[>] sigma) (𝓝 (0:ℝ)) := by
    apply (tendsto_zero_iff_norm_tendsto_zero).mpr
    apply squeeze_zero'
      (Eventually.of_forall (fun s => norm_nonneg
        ((s-sigma)*((∑' q : Orbit, green s q) -
          (∑' q : Orbit, epstein s q)))))
      ?_ hBoundZero
    filter_upwards [hEventually] with s hs
    simpa only [Real.norm_eq_abs] using hs
  have hTotal := hDiffZero.add hEpsteinPole
  convert hTotal using 1
  · ext s
    ring
  · simp


/-- **Normalization-aware** fixed-class residue transfer.

For the ACTUAL Arakelov metric the leading Green residue need not
equal the unscaled Epstein residue. A positive scalar c accounts
for the original covolume, unit quotient, torsion-unit and metric
normalizations. This theorem derives the residue c*rho from an
INDIVIDUAL-ORBIT summable error of `green-c*epstein`.
It does not assume an arbitrary equality of final zeta residues. -/
theorem fixedClass_green_residue_of_scaled_Epstein_error
    {Orbit : Type*}
    (green epstein : ℝ → Orbit → ℝ)
    (majorant : Orbit → ℝ)
    (sigma rho c delta : ℝ)
    (hrho : 0 < rho) (hc : 0 < c) (hdelta : 0 < delta)
    (hMajorantSummable : Summable majorant)
    (hMajorantNonneg : ∀ q, 0 ≤ majorant q)
    (hSeriesSummable : ∀ s, sigma < s →
      s < sigma + delta →
      Summable (green s) ∧ Summable (epstein s))
    (hTermError : ∀ s, sigma < s →
      s < sigma + delta → ∀ q,
      |green s q - c*epstein s q| ≤ majorant q)
    (hEpsteinPole : Tendsto (fun s : ℝ =>
        (s - sigma) * ∑' q : Orbit, epstein s q)
      (𝓝[>] sigma) (𝓝 rho)) :
    Tendsto (fun s : ℝ =>
      (s - sigma) * ∑' q : Orbit, green s q)
      (𝓝[>] sigma) (𝓝 (c*rho)) ∧ 0 < c*rho := by
  have hPoleScaled : Tendsto (fun s : ℝ =>
      (s - sigma) * ∑' q : Orbit, c*epstein s q)
      (𝓝[>] sigma) (𝓝 (c*rho)) := by
    have hh := hEpsteinPole.const_mul c
    convert hh using 1
    · ext s
      rw [tsum_mul_left]
      ring
  have hScaledSummable : ∀ s, sigma < s →
      s < sigma + delta →
      Summable (green s) ∧
        Summable (fun q : Orbit => c*epstein s q) := by
    intro s hs hsδ
    obtain ⟨hg, he⟩ := hSeriesSummable s hs hsδ
    exact ⟨hg, he.mul_left c⟩
  refine ⟨?_, mul_pos hc hrho⟩
  exact fixedClass_green_residue_of_summable_Epstein_error
    green (fun s q => c*epstein s q)
    majorant sigma (c*rho) delta
    (mul_pos hc hrho) hdelta
    hMajorantSummable hMajorantNonneg
    hScaledSummable hTermError hPoleScaled

end ArithCoh.Faltings.Calculus
