module

public import RequestProject.Archimedean.WentworthLemma33DomainCore
public import RequestProject.Archimedean.WentworthFourierTransferRemainder

set_option autoImplicit false

/-!
# Wentworth Lemma 3.3: closed graphs, not an everywhere-defined E

A bounded inverse R : H →L[ℝ] H defines a closed graph for the
unbounded forward continuation E by the equation x = R y. For the
diagonal model we identify this graph with the subtype-valued forward
map. For the mixed harmonic Fourier model we identify it with the
literal ODE trace under the *explicit* Green positivity hypothesis.

These are coefficient-space theorems; constructing geometric DtN maps,
Sobolev traces, Parseval on the complete complex circle, and the BFK
determinant is separate work.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierTransferOperator
open ArithCoh.Archimedean.WentworthHarmonicQ
open ArithCoh.Archimedean.WentworthFourierGreen

/-- Closed relation underlying the diagonal unbounded continuation.
The first coordinate is initial boundary data, the second the continued
trace. It is defined via the everywhere-bounded inverse. -/
def diagonalGraph (t : ℝ) (ht : 0 ≤ t) : Set (H × H) :=
  {p | p.1 = outwardCLM t ht p.2}

/-- Closedness is not inferred from a fictitious bounded forward map.
It follows from continuity of the inverse and of the projections. -/
theorem diagonalGraph_isClosed (t : ℝ) (ht : 0 ≤ t) :
    IsClosed (diagonalGraph t ht) := by
  change IsClosed {p : H × H | p.1 = outwardCLM t ht p.2}
  exact isClosed_eq continuous_fst
    ((outwardCLM t ht).continuous.comp continuous_snd)

/-- The closed relation is EXACTLY the graph of the previously
constructed subtype-valued inward map. -/
theorem diagonalGraph_iff (t : ℝ) (ht : 0 ≤ t) (p : H × H) :
    p ∈ diagonalGraph t ht ↔
      ∃ f : CorrectDomain t, p = (f.val, forward t f) := by
  constructor
  · intro hp
    refine ⟨backward t ht p.2, ?_⟩
    apply Prod.ext
    · change p.1 = (backward t ht p.2).val
      exact hp
    · exact (forward_backward t ht p.2).symm
  · rintro ⟨f, rfl⟩
    change f.val = outwardCLM t ht (forward t f)
    exact (congrArg Subtype.val (backward_forward t ht f)).symm

/-- For a genuinely mixed bounded Fourier perturbation Q, the graph of
the literal harmonic ODE continuation is also closed provided the
specified Green-positive form is verified. -/
def greenGraph (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) : Set (H × H) :=
  {p | p.1 = harmonicInverseCLM t ht Q hGreen p.2}

theorem greenGraph_isClosed (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) :
    IsClosed (greenGraph t ht Q hGreen) := by
  change IsClosed {p : H × H |
    p.1 = harmonicInverseCLM t ht Q hGreen p.2}
  exact isClosed_eq continuous_fst
    ((harmonicInverseCLM t ht Q hGreen).continuous.comp continuous_snd)

/-- The closed relation really IS the graph of the literal ODE harmonic
trace on its maximal weighted domain, not merely an abstract closed
relation with a coincidentally bounded inverse. -/
theorem greenGraph_iff (t : ℝ) (ht : 0 ≤ t)
    (Q : H →L[ℝ] H) (hGreen : GreenPositive Q) (p : H × H) :
    p ∈ greenGraph t ht Q hGreen ↔
      HarmonicDomain t Q p.1 ∧
      (fun n : ℕ => harmonicPosition Q p.1 n t) =
        (fun n : ℕ => p.2 n) := by
  constructor
  · intro hp
    change p.1 = harmonicInverseCLM t ht Q hGreen p.2 at hp
    rw [harmonicInverseCLM_eq_actual] at hp
    constructor
    · rw [hp]
      exact greenHarmonicInverse_mem_domain t ht Q hGreen p.2
    · rw [hp]
      exact greenHarmonicPosition_inverse t ht Q hGreen p.2
  · rintro ⟨hdom, heq⟩
    have heqH :
        (⟨(fun n : ℕ => harmonicPosition Q p.1 n t),
          (memℓp_two_iff_squareSummable _).2 hdom⟩ : H) = p.2 := by
      apply lp.ext
      funext n
      exact congrFun heq n
    have hinv := greenHarmonicInverse_position t ht Q hGreen p.1 hdom
    rw [heqH] at hinv
    change p.1 = harmonicInverseCLM t ht Q hGreen p.2
    rw [harmonicInverseCLM_eq_actual]
    exact hinv.symm

end ArithCoh.Archimedean.WentworthLemma33

end
