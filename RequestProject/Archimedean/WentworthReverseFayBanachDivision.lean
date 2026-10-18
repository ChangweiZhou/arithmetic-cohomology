module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Topology.ContinuousMap.Compact

set_option autoImplicit false

/-!
# Wentworth Lemma 4.9: uniform analytic division for an entire Fay family

The previous reverse slice proved b_0(t)/t and
(a_n(t)-b_(n+1)(t))/t analytic one coefficient at a time.
That does not alone prove that the resulting infinite power-series
families f(t,x),g(t,x) converge normally on a common polydisk.

The CORRECT analytic strengthening is division in a complete Banach
space V of simultaneously controlled coefficient functions.
The genuine Mathlib Taylor theorem constructs a V-valued holomorphic
quotient, and its norm is uniformly bounded near t=0.

We also specialize this to continuous functions on a compact
parameter-space K with the supremum norm. This gives bounds
UNIFORMLY IN x, not merely pointwise boundedness.

Remaining geometric obligation: prove that Fay's normalized
differential coefficients form an analytic map into an appropriate
Banach space of holomorphic functions on a smaller fixed disk.
This file does not assume or prove the original Fay expansion.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

open Filter

/-- Analytic division in ANY complex Banach target. A vanishing
holomorphic V-valued family has a holomorphic, uniformly controlled
remainder on a neighborhood of the plumbing node. -/
theorem fayBanach_factor_of_zero
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V]
    (F : ℂ → V)
    (hF : AnalyticAt ℂ F 0)
    (hFzero : F 0 = 0) :
    ∃ G : ℂ → V,
      AnalyticAt ℂ G 0 ∧
      (∀ t : ℂ, F t = t • G t) ∧
      (∀ᶠ t in nhds (0 : ℂ), ‖G t‖ ≤ ‖G 0‖ + 1) := by
  obtain ⟨G, hG, hTaylor⟩ := hF.exists_eq_sum_add_pow_mul 1
  have hFactor (t : ℂ) : F t = t • G t := by
    simpa only [Finset.sum_range_one, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_zero, one_smul,
      iteratedDeriv_zero, hFzero, zero_add,
      pow_one] using hTaylor t
  have hNorm :
      Tendsto (fun t : ℂ => ‖G t‖) (nhds 0) (nhds ‖G 0‖) :=
    (continuous_norm.tendsto (G 0)).comp hG.continuousAt
  have hBound : ∀ᶠ t in nhds (0 : ℂ), ‖G t‖ ≤ ‖G 0‖ + 1 := by
    filter_upwards [hNorm.eventually
      (eventually_lt_nhds (by linarith : ‖G 0‖ < ‖G 0‖ + 1))]
      with t ht
    exact ht.le
  exact ⟨G, hG, hFactor, hBound⟩

/-- Two coupled analytic families can be divided by t with
one common neighborhood and one uniform Banach-norm bound.
This is the coupled f/g version of Wentworth's (4.18). -/
theorem fayBanach_two_families_factor
    {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    (F : ℂ → V) (G : ℂ → W)
    (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    (hFzero : F 0 = 0) (hGzero : G 0 = 0) :
    ∃ (P : ℂ → V) (Q : ℂ → W),
      AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ Q 0 ∧
      (∀ t, F t = t • P t ∧ G t = t • Q t) ∧
      (∀ᶠ t in nhds (0 : ℂ),
        ‖P t‖ ≤ ‖P 0‖ + 1 ∧ ‖Q t‖ ≤ ‖Q 0‖ + 1) := by
  obtain ⟨P, hP, hPf, hPb⟩ :=
    fayBanach_factor_of_zero F hF hFzero
  obtain ⟨Q, hQ, hQf, hQb⟩ :=
    fayBanach_factor_of_zero G hG hGzero
  refine ⟨P, Q, hP, hQ, (fun t => ⟨hPf t, hQf t⟩), ?_⟩
  exact hPb.and hQb

/-- Apply the same Banach-valued analytic division to the entire
continuous family over a compact coordinate disk. The resulting
quotient is uniformly bounded over ALL spatial points simultaneously.
The analytic-in-t assumption in C(K,C) must be produced from the
actual normally convergent Fay family, not from pointwise analyticity. -/
theorem fayCompactFamily_factor_uniform
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [CompleteSpace C(X, ℂ)]
    (F : ℂ → C(X, ℂ))
    (hF : AnalyticAt ℂ F 0)
    (hFzero : F 0 = 0) :
    ∃ G : ℂ → C(X, ℂ),
      AnalyticAt ℂ G 0 ∧
      (∀ (t : ℂ) (x : X), F t x = t * G t x) ∧
      (∀ᶠ t in nhds (0 : ℂ), ∀ x : X,
        ‖G t x‖ ≤ ‖G 0‖ + 1) := by
  obtain ⟨G, hG, hFactor, hBound⟩ :=
    fayBanach_factor_of_zero F hF hFzero
  refine ⟨G, hG, ?_, ?_⟩
  · intro t x
    have h := congrArg (fun p : C(X, ℂ) => p x) (hFactor t)
    change F t x = t * G t x at h
    exact h
  · filter_upwards [hBound] with t ht x
    exact (ContinuousMap.norm_coe_le_norm (G t) x).trans ht

end ArithCoh.Archimedean.WentworthReverse
end
