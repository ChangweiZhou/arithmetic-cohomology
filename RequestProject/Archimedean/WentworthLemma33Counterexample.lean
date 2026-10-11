module

public import RequestProject.Archimedean.WentworthLemma33DomainCore
public import RequestProject.Archimedean.WentworthInfiniteFourierProperDomain

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: the formal counterexample to an all-lp² domain

For t>0 the Fourier data f_n = exp(-nt) belong to lp² but inward
continuation gives the constant sequence 1, which does not belong to lp².
This is an explicit witness that the paper's unrestricted L² quantifier
cannot literally describe the domain of an unbounded continuation.

This is a diagonal exterior-disk example, not a counterexample to the
geometric determinant theorem or the corrected graph-domain estimate.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert

/-- Even an exponentially decaying real Fourier sequence in actual lp²
need not lie in the inward continuation domain at positive collar time. -/
theorem exists_l2_outside_domain (t : ℝ) (ht : 0 < t) :
    ∃ f : H, ¬ InwardDomain t (fun n => f n) := by
  let f : H :=
    ⟨outward t (fun _ : ℕ => (1 : ℝ)),
      (memℓp_two_iff_squareSummable _).2 (outward_one_squareSummable t ht)⟩
  refine ⟨f, ?_⟩
  exact outward_one_not_inward_domain t

/-- The corrected domain is a strict subset of actual Hilbert lp².
No coercion can make the unbounded inward map a total H → H function. -/
theorem domain_not_all_l2 (t : ℝ) (ht : 0 < t) :
    ¬ Function.Surjective (fun f : CorrectDomain t => f.val) := by
  intro hsurj
  obtain ⟨f, hf⟩ := exists_l2_outside_domain t ht
  obtain ⟨g, hg⟩ := hsurj f
  apply hf
  simpa only [hg] using g.property

end ArithCoh.Archimedean.WentworthLemma33

end
