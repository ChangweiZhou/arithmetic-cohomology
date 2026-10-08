import RequestProject.Parshin.PrymSeparatingRR.Expansion

/-!
One-node Riemann--Roch norm ledger, in unsquared determinant norms.

The inputs are individual analytic and geometric comparisons. This file
does not construct spectral determinants, Faltings's delta invariant,
admissible roots, or extending metrized DRR isometries. In particular an
algebraic Picard relation cannot supply the norm identities below.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace ArithCoh.Parshin.PrymOneNodeBosonization
open PrymArakelovSeparating PrymSeparatingRR

/-- The negative-log corrected cost retains every individual RR error. -/
def nodeCorrectedCost (target : ℝ) (roots vertical errors : Fin 63 → ℝ)
    (targetError : ℝ) : ℝ :=
  -target + (2/21) * (∑ i, roots i) - (1/21) * (∑ i, vertical i) +
    (targetError - (2/21) * (∑ i, errors i))/12

/-- Raw root/target norm budget before vertical and RR corrections. -/
def nodeRawCost (target : ℝ) (roots : Fin 63 → ℝ) : ℝ :=
  -target + (2/21) * (∑ i, roots i)

/-- Twelfth-power DRR comparisons imply exact correlated cancellation.
The vertical terms and comparison errors are retained before cancellation;
no boundedness or favorable sign is assumed. -/
theorem node_corrected_cost_exact (L base target targetError : ℝ)
    (roots vertical errors : Fin 63 → ℝ)
    (hroot : ∀ i, 12 * roots i = 12 * base + 6 * vertical i + errors i)
    (htarget : 12 * target = 156 * base - 12 * L + targetError) :
    nodeCorrectedCost target roots vertical errors targetError = L - 7 * base := by
  have hs : 12 * (∑ i, roots i) = 756 * base +
      6 * (∑ i, vertical i) + (∑ i, errors i) := by
    have h : (∑ i : Fin 63, 12 * roots i) =
        ∑ i : Fin 63, (12 * base + 6 * vertical i + errors i) :=
      Finset.sum_congr rfl (fun i _ => hroot i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    norm_num at h
    linarith
  unfold nodeCorrectedCost
  linarith

/-- Individual root comparisons determine the sum while retaining every
vertical and RR-error contribution. -/
theorem node_root_sum_exact (base : ℝ) (roots vertical errors : Fin 63 → ℝ)
    (hroot : ∀ i, 12 * roots i = 12 * base + 6 * vertical i + errors i) :
    (∑ i, roots i) = 63 * base + (1/2) * (∑ i, vertical i) +
      (∑ i, errors i)/12 := by
  have h : (∑ i : Fin 63, 12 * roots i) =
      ∑ i : Fin 63, (12 * base + 6 * vertical i + errors i) :=
    Finset.sum_congr rfl (fun i _ => hroot i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith

/-- Thirty-two ramified labels with individual quarter-length pairings
give the vertical sum coefficient. The ramified labels and their genuine
metric comparisons remain geometric inputs. -/
theorem ramified_vertical_sum_profile {X : Type*} {l : Filter X}
    {L : X → ℝ} {vertical : Fin 63 → X → ℝ}
    (ramified : Finset (Fin 63)) (hCard : ramified.card = 32)
    (hVertical : ∀ i, LogExpansion l L (vertical i)
      (if i ∈ ramified then -(1/4) else 0) 0) :
    LogExpansion l L (fun x => ∑ i, vertical i x) (-8) 0 := by
  classical
  have h := expansion_sum hVertical
  have hs : (∑ i : Fin 63, if i ∈ ramified then -(1/4:ℝ) else 0) = -8 := by
    rw [Finset.sum_ite]
    norm_num [hCard]
  rw [hs] at h
  simpa only [Finset.sum_const_zero] using h

/-- The root sum profile is deduced from individual twelfth-power equations,
rather than assuming that ordinary and ramified roots have equal slopes. -/
theorem one_node_root_quillen_sum {X : Type*} {l : Filter X}
    {L base : X → ℝ} {roots vertical errors : Fin 63 → X → ℝ}
    (hBase : LogExpansion l L base (11/108) 0)
    (hVertical : LogExpansion l L (fun x => ∑ i, vertical i x) (-8) 0)
    (hError : ∀ i, LogExpansion l L (errors i) 0 0)
    (hRoot : ∀ᶠ x in l, ∀ i,
      12 * roots i x = 12 * base x + 6 * vertical i x + errors i x) :
    LogExpansion l L (fun x => ∑ i, roots i x) (29/12) 0 := by
  have he := expansion_sum hError
  simp only [Finset.sum_const_zero] at he
  have h := logExpansion_add
    (logExpansion_add (logExpansion_smul hBase 63) (logExpansion_smul hVertical (1/2)))
    (logExpansion_smul he (1/12))
  norm_num at h
  apply expansion_congr h
  filter_upwards [hRoot] with x hx
  have hs := node_root_sum_exact (base x) (fun i => roots i x)
    (fun i => vertical i x) (fun i => errors i x) hx
  linarith [hs]

/-- Target Quillen profile from its actual twelfth-power DRR comparison. -/
theorem one_node_target_quillen {X : Type*} {l : Filter X}
    {L base target error : X → ℝ}
    (hBase : LogExpansion l L base (11/108) 0)
    (hError : LogExpansion l L error 0 0)
    (hTarget : ∀ᶠ x in l,
      12 * target x = 156 * base x - 12 * L x + error x) :
    LogExpansion l L target (35/108) 0 := by
  have hL : LogExpansion l L L 1 0 :=
    ⟨0, le_rfl, Eventually.of_forall (by intro x; simp)⟩
  have h := expansion_from_twelfth
    (logExpansion_sub (logExpansion_smul hBase 156) (logExpansion_smul hL 12))
    hError hTarget
  norm_num at h
  exact h

/-- The raw coefficient differs from the complete corrected coefficient:
vertical and RR corrections cannot be discarded as another saving. -/
theorem raw_packet_expansion {X : Type*} {l : Filter X}
    {L base target targetError : X → ℝ}
    {roots vertical errors : Fin 63 → X → ℝ}
    (hBase : LogExpansion l L base (11/108) 0)
    (hVertical : LogExpansion l L (fun x => ∑ i, vertical i x) (-8) 0)
    (hError : ∀ i, LogExpansion l L (errors i) 0 0)
    (hTargetError : LogExpansion l L targetError 0 0)
    (hRoots : ∀ᶠ x in l, ∀ i,
      12 * roots i x = 12 * base x + 6 * vertical i x + errors i x)
    (hTarget : ∀ᶠ x in l,
      12 * target x = 156 * base x - 12 * L x + targetError x) :
    LogExpansion l L (fun x => nodeRawCost (target x) (fun i => roots i x))
      (-(71/756)) 0 := by
  have hs := logExpansion_add
    (logExpansion_smul (one_node_target_quillen hBase hTargetError hTarget) (-1))
    (logExpansion_smul (one_node_root_quillen_sum hBase hVertical hError hRoots) (2/21))
  norm_num at hs
  simpa only [nodeRawCost, neg_one_mul] using hs

/-- The actual one-node Hodge and delta profiles cancel their loglog terms
in the base Quillen norm. Faltings/de Jong's exact metric comparison is
an explicit primitive input, rather than a final Quillen slope premise. -/
theorem one_node_base_quillen {X : Type*} {l : Filter X}
    {L hodge delta quillen : X → ℝ} (genusConstant : ℝ)
    (hH : LogExpansion l L hodge 0 (1/2))
    (hD : LogExpansion l L delta (11/9) (-6))
    (hCompare : ∀ᶠ x in l,
      12 * quillen x = 12 * hodge x + delta x + genusConstant) :
    LogExpansion l L quillen (11/108) 0 := by
  have h := logExpansion_add (logExpansion_smul hH 12) hD
  norm_num at h
  have hq := expansion_from_twelfth h (expansion_const l L genusConstant) hCompare
  norm_num at hq
  exact hq

/-- The full corrected coefficient follows from the individual RR identities.
No root/vertical asymptotic and no bounded RR-error assumption is needed
for this exact cancellation, when the errors occur with their true signs. -/
theorem one_node_corrected_cost_profile {X : Type*} {l : Filter X}
    {L base target targetError : X → ℝ}
    {roots vertical errors : Fin 63 → X → ℝ}
    (hBase : LogExpansion l L base (11/108) 0)
    (hRoots : ∀ᶠ x in l, ∀ i,
      12 * roots i x = 12 * base x + 6 * vertical i x + errors i x)
    (hTarget : ∀ᶠ x in l,
      12 * target x = 156 * base x - 12 * L x + targetError x) :
    LogExpansion l L (fun x => nodeCorrectedCost (target x)
      (fun i => roots i x) (fun i => vertical i x) (fun i => errors i x)
      (targetError x)) (31/108) 0 := by
  have hL : LogExpansion l L L 1 0 :=
    ⟨0, le_rfl, Eventually.of_forall (by intro x; simp)⟩
  have h := logExpansion_sub hL (logExpansion_smul hBase 7)
  norm_num at h
  apply expansion_congr h
  filter_upwards [hRoots, hTarget] with x hr ht
  exact (node_corrected_cost_exact (L x) (base x) (target x) (targetError x)
    (fun i => roots i x) (fun i => vertical i x) (fun i => errors i x) hr ht).symm

/-- Faltings/Hodge input and individual norm comparisons suffice to produce
the complete corrected coefficient, without postulating a final upper bound. -/
theorem one_node_faltings_rr_pipeline {X : Type*} {l : Filter X}
    {L hodge delta base target targetError : X → ℝ}
    {roots vertical errors : Fin 63 → X → ℝ} (genusConstant : ℝ)
    (hH : LogExpansion l L hodge 0 (1/2))
    (hD : LogExpansion l L delta (11/9) (-6))
    (hCompare : ∀ᶠ x in l,
      12 * base x = 12 * hodge x + delta x + genusConstant)
    (hRoots : ∀ᶠ x in l, ∀ i,
      12 * roots i x = 12 * base x + 6 * vertical i x + errors i x)
    (hTarget : ∀ᶠ x in l,
      12 * target x = 156 * base x - 12 * L x + targetError x) :
    LogExpansion l L (fun x => nodeCorrectedCost (target x)
      (fun i => roots i x) (fun i => vertical i x) (fun i => errors i x)
      (targetError x)) (31/108) 0 :=
  one_node_corrected_cost_profile (one_node_base_quillen genusConstant hH hD hCompare)
    hRoots hTarget

/-- In this convention the corrected local cost diverges positively. This
is a local diagnostic, not a global arithmetic counterexample or bound. -/
theorem one_node_corrected_cost_diverges {X : Type*} {l : Filter X}
    {L cost : X → ℝ} (hL : Tendsto L l atTop)
    (hCost : LogExpansion l L cost (31/108) 0) :
    Tendsto cost l atTop :=
  positive_ratio_tendsto_atTop hL (logExpansion_ratio hL hCost) (by norm_num)

end ArithCoh.Parshin.PrymOneNodeBosonization
