module

public import RequestProject.Archimedean.WentworthCircleAbsDSymmetric
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false

/-!
# Adjoint maximality of the genuine two-sided Haar Fourier |D|

The original Wentworth Fourier |D| acts on the ACTUAL probability-
Haar L² space with *signed* integer modes, on its exact weighted
ℓ² domain. This file tests a proposed Hilbert adjoint pair against
each genuine Fourier basis mode and identifies its weighted
coefficient sequence with the Fourier transform of the proposed
output. That sequence is therefore square summable.

This is not a conditional Fourier model for the compact-surface
DtN: it is the actual explicit unbounded |n| multiplier already
present in the repository, on its original maximal domain.

The resulting exact iff is the core analytic step of a fully
self-adjoint partial-operator presentation of |D|, necessary before
a rigorous bounded or relatively bounded perturbation comparison.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped Topology InnerProductSpace ComplexConjugate ENNReal

/-- A true signed Fourier coefficient is exactly the complex
Haar-L² inner product with its corresponding orthonormal
exponential basis vector. -/
theorem coeff_eq_inner_mode (f : H) (n : ℤ) :
    coeff f n = inner ℂ (mode n) f := by
  simpa only [coeff, transform, mode,
    HilbertBasis.repr_apply_apply]

/-- For the ACTUAL full two-sided Haar |D|, any proposed adjoint
pair (f,g) that satisfies the original Hilbert adjoint relation
against ALL vectors of the original weighted ℓ² domain must be
a genuine graph pair: f is in the same maximal weighted domain
and |D|f=g.

No closed-range, self-adjointness or regularity axiom is supplied.
The key test vectors are the genuine signed Fourier modes and
the graph-domain inclusion of each is already proved. -/
theorem absD_adjoint_pair_forces_graph
    (f g : H)
    (h : ∀ u : absDDomain,
      inner ℂ (absD u) f = inner ℂ u.val g) :
    ∃ hf : f ∈ absDDomain,
      absD ⟨f, hf⟩ = g := by
  have hCoeffs (n : ℤ) :
      (frequency n : ℂ) * coeff f n = coeff g n := by
    have hn := h ⟨mode n, mode_mem_domain n⟩
    rw [absD_mode] at hn
    rw [inner_smul_left, Complex.conj_ofReal] at hn
    rw [← coeff_eq_inner_mode f n, ← coeff_eq_inner_mode g n] at hn
    exact hn
  have hf : f ∈ absDDomain := by
    change Memℓp (fun n : ℤ =>
      (frequency n : ℂ) * coeff f n) 2
    convert (lp.memℓp (transform g)) using 1
    funext n
    exact hCoeffs n
  refine ⟨hf, ?_⟩
  apply coeff_ext
  intro n
  rw [coeff_absD]
  exact hCoeffs n

/-- Exact graph characterization by the maximal Hilbert adjoint
pairing: every pair satisfying the adjoint tests is a graph pair,
and every genuine graph pair satisfies those tests by the
already established full two-sided Hermitian symmetry.

This is not a statement about the compact Riemann surface
geometric DtN or its yet-unproved bounded Fourier remainder. -/
theorem absD_adjoint_pair_iff_graph (f g : H) :
    (∀ u : absDDomain,
      inner ℂ (absD u) f = inner ℂ u.val g) ↔
      ∃ hf : f ∈ absDDomain, absD ⟨f, hf⟩ = g := by
  constructor
  · exact absD_adjoint_pair_forces_graph f g
  · rintro ⟨hf, rfl⟩ u
    exact absD_hermitian_symmetric u ⟨f, hf⟩

end ArithCoh.Archimedean.WentworthCircle
end
