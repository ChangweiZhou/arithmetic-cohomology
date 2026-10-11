module

public import RequestProject.Archimedean.WentworthLemma33SharpInverse

set_option autoImplicit false

/-!
# Wentworth 2008 Lemma 3.3: the corrected sharp forward graph inequality

This re-expresses the kernel-checked sharp Green inverse as the precise
forward statement of Wentworth Lemma 3.3, with the quantifier restricted
to the genuine maximal harmonic graph domain.

No false H → H forward operator is introduced, and no C∞-to-analytic
extension is assumed. All t>0 are allowed; Q need not be diagonal,
self-adjoint or small. Mean-zero boundary inputs suffice; alternatively
an exterior Q with zero output constant mode gives the estimate on the
entire graph.

A geometric DtN proof, complex two-sided Fourier circle, BFK determinant
and full bosonization are NOT claimed here.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthLemma33

open ArithCoh.Archimedean.WentworthHilbert
open ArithCoh.Archimedean.WentworthFourierDomain
open ArithCoh.Archimedean.WentworthFourierGreen
open ArithCoh.Archimedean.WentworthHarmonicQ

/-- The *actual* ℓ² output of the original harmonic ODE trace,
only defined for inputs in its maximal graph domain. -/
def harmonicTraceHilbert (t : ℝ) (Q : H →L[ℝ] H)
    (f : H) (hf : HarmonicDomain t Q f) : H :=
  ⟨(fun n : ℕ => harmonicPosition Q f n t),
    (memℓp_two_iff_squareSummable _).2 hf⟩

@[simp] theorem harmonicTraceHilbert_apply
    (t : ℝ) (Q : H →L[ℝ] H) (f : H)
    (hf : HarmonicDomain t Q f) (n : ℕ) :
    (harmonicTraceHilbert t Q f hf) n = harmonicPosition Q f n t := rfl

/-- The sharp source-style lower bound holds on the actual unbounded
Fourier graph, for mean-zero initial data and arbitrary Green-positive
bounded mode mixing Q. -/
theorem green_harmonic_graph_lower_bound_meanzero
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q) (f : H)
    (hf : HarmonicDomain t Q f) (hfzero : f 0 = 0) :
    ‖f‖ ≤ ‖harmonicTraceHilbert t Q f hf‖ := by
  let g : H := harmonicTraceHilbert t Q f hf
  have hgzero : g 0 = 0 := by
    change harmonicPosition Q f 0 t = 0
    rw [harmonicPosition_zero_mode]
    exact hfzero
  have hinv : greenHarmonicInverse t ht.le Q hGreen g = f :=
    greenHarmonicInverse_position t ht.le Q hGreen f hf
  calc
    ‖f‖ = ‖greenHarmonicInverse t ht.le Q hGreen g‖ :=
      congrArg norm hinv.symm
    _ ≤ ‖g‖ := green_inverse_sharp_meanzero t ht Q hGreen g hgzero

/-- If Q respects the geometric constant-mode output, the corrected
Wentworth Lemma 3.3 norm-one bound holds for every graph-domain input,
not only inputs satisfying f₀=0. -/
theorem green_harmonic_graph_lower_bound_zero_range
    (t : ℝ) (ht : 0 < t) (Q : H →L[ℝ] H)
    (hGreen : GreenPositive Q)
    (hQzero : ∀ x : H, (Q x) 0 = 0)
    (f : H) (hf : HarmonicDomain t Q f) :
    ‖f‖ ≤ ‖harmonicTraceHilbert t Q f hf‖ := by
  let g : H := harmonicTraceHilbert t Q f hf
  have hinv : greenHarmonicInverse t ht.le Q hGreen g = f :=
    greenHarmonicInverse_position t ht.le Q hGreen f hf
  calc
    ‖f‖ = ‖greenHarmonicInverse t ht.le Q hGreen g‖ :=
      congrArg norm hinv.symm
    _ ≤ ‖g‖ :=
      green_inverse_sharp_of_zero_range t ht Q hGreen hQzero g

end ArithCoh.Archimedean.WentworthLemma33

end
