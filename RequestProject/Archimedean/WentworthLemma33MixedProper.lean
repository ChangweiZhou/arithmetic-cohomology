module

public import RequestProject.Archimedean.WentworthLemma33ClosedGraph
public import RequestProject.Archimedean.WentworthLemma33Counterexample

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: proper domain for every Green-positive mixed model

This strengthens the explicit diagonal proper-domain witness.
For any *bounded*, possibly noncommuting Q with the checked weighted
Green positivity hypothesis, the normalized map
A_t = I + harmonicK(t,Q) has a bounded two-sided inverse.

Choose w_n = exp(-nt) in lp², and let f = A_t⁻¹ w. The *literal*
modewise harmonic continuation satisfies E_t f = exp(nt) w_n = 1,
which is not square-summable. Consequently its graph domain is proper
for every t>0. This argument does not assume Q=0, diagonal Q, small
operator norm, or a bounded forward harmonic extension.

Q is a supplied coefficient-space correction. There is still no
construction of the actual geometric punctured-surface DtN operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthFourierGreen

/-- An explicit lp² datum with non-lp² harmonic continuation exists for
every positive collar and EVERY Green-positive bounded mixed Q. -/
theorem mixed_exists_l2_outside_domain
    (t : ℝ) (htpos : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) :
    ∃ f : H, ¬ HarmonicDomain t Q f := by
  have ht : 0 ≤ t := htpos.le
  let w : H :=
    ⟨outward t (fun _ : ℕ => (1 : ℝ)),
      (memℓp_two_iff_squareSummable _).2
        (outward_one_squareSummable t htpos)⟩
  let f : H := greenNormalizedInverse t ht Q hGreen w
  refine ⟨f, ?_⟩
  intro hf
  have hA : (1 + harmonicK t ht Q) f = w :=
    greenNormalized_inverse_right t ht Q hGreen w
  have htrace :
      (fun n : ℕ => harmonicPosition Q f n t) =
        inward t (fun n : ℕ => w n) := by
    funext n
    rw [harmonicPosition_eq_graphForward Q f n t ht]
    change inward t (fun j => ((1 + harmonicK t ht Q) f) j) n =
      inward t (fun j => w j) n
    rw [hA]
  have hbad : InwardDomain t (outward t (fun _ : ℕ => (1 : ℝ))) := by
    change SquareSummable (inward t (outward t (fun _ : ℕ => (1 : ℝ))))
    change SquareSummable (fun n : ℕ => harmonicPosition Q f n t) at hf
    rw [htrace] at hf
    exact hf
  exact outward_one_not_inward_domain t hbad

/-- This is a genuine strict-subtype theorem, not just a formally
unbounded norm estimate: the total lp² space is NOT the harmonic domain. -/
theorem mixed_domain_not_all_l2
    (t : ℝ) (htpos : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) :
    ¬ Function.Surjective (fun f : HarmonicGraph t Q => f.val) := by
  intro hsurj
  obtain ⟨f, hf⟩ := mixed_exists_l2_outside_domain t htpos Q hGreen
  obtain ⟨g, hg⟩ := hsurj f
  apply hf
  simpa only [hg] using g.property

end ArithCoh.Archimedean.WentworthLemma33

end
