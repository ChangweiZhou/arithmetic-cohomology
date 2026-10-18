module

public import RequestProject.Archimedean.WentworthCircleAbsDPartialOperator
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false

/-!
# Self-adjointness of the TRUE unbounded two-sided Haar Fourier |D|

The genuine signed-frequency maximal Fourier |D| was previously
constructed on the probability-Haar complex L² circle, with an
independently proved dense weighted Fourier domain and closed graph.

The new adjoint-pair characterization showed that every (f,g)
satisfying the genuine Hilbert adjoint pairing against all Fourier
domain test functions belongs to the ORIGINAL |D| graph.
Combined with off-diagonal Hermitian symmetry, this proves equality
of the Hilbert adjoint and original unbounded operator.

This theorem concerns the TRUE universal two-sided |D|, not the
geometric exterior DtN on the compact complex fibre. The latter
still needs a real-domain comparison and actual bounded remainder
analysis before any self-adjointness transfer is available.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped Topology InnerProductSpace ComplexConjugate

/-- The true maximal signed Fourier |D| is formally self-adjoint on
the original weighted domain: this is its already proved exact
complex Haar Hermitian symmetry expressed in the PARTIAL
operator's actual graph domain. -/
theorem absDPartial_formalSelfAdjoint :
    absDPartial.IsFormalAdjoint absDPartial := by
  intro v w
  let u : absDDomain := ⟨(v : H), by
    rw [← absDPartial_domain_eq]
    exact v.property⟩
  let z : absDDomain := ⟨(w : H), by
    rw [← absDPartial_domain_eq]
    exact w.property⟩
  have hv : absDPartial v = absD u :=
    absDPartial_apply u
  have hw : absDPartial w = absD z :=
    absDPartial_apply z
  change inner ℂ (absDPartial v) (w : H) =
    inner ℂ (v : H) (absDPartial w)
  rw [hv, hw]
  exact absD_hermitian_symmetric u z

/-- The genuine maximal two-sided Haar Fourier multiplier is
SELF-ADJOINT AS A PARTIAL UNBOUNDED OPERATOR: its adjoint graph
is precisely the ORIGINAL weighted Fourier graph.

The hard inclusion (adjoint graph into original graph) tests
against each genuine signed Fourier basis mode and uses the
resulting ℓ² coefficient identity, not a spectral extension axiom. -/
theorem absDPartial_isSelfAdjoint :
    IsSelfAdjoint absDPartial := by
  let T := absDPartial
  have hDense : Dense (T.domain : Set H) :=
    absDPartial_denseDomain
  have hCore : T.graph ≤ T.adjoint.graph := by
    exact LinearPMap.le_graph_of_le
      (absDPartial_formalSelfAdjoint.le_adjoint hDense)
  have hAdj : T.adjoint.graph ≤ T.graph := by
    intro p hp
    have hAdjEq : T.adjoint.graph = T.graph.adjoint :=
      LinearPMap.adjoint_graph_eq_graph_adjoint hDense
    rw [hAdjEq] at hp
    have hTests (u : absDDomain) :
        inner ℂ (absD u) p.1 = inner ℂ u.val p.2 := by
      have hu : (u.val, absD u) ∈ T.graph := by
        rw [absDPartial_graph_eq]
        change (u.val, absD u) ∈ absDGraph
        exact (absDGraph_iff _).mpr ⟨u, rfl⟩
      have hz := (Submodule.mem_adjoint_iff T.graph p).mp hp
        u.val (absD u) hu
      exact sub_eq_zero.mp hz
    obtain ⟨hf, hvalue⟩ :=
      absD_adjoint_pair_forces_graph p.1 p.2 hTests
    rw [absDPartial_graph_eq]
    change p ∈ absDGraph
    exact (absDGraph_iff p).mpr
      ⟨⟨p.1, hf⟩, Prod.ext rfl hvalue.symm⟩
  change T.adjoint = T
  apply LinearPMap.eq_of_eq_graph
  exact le_antisymm hAdj hCore

/-- Exact equality of Hilbert adjoint and the original Fourier
multiplier as genuine partial operators, including the domain. -/
theorem absDPartial_adjoint_eq :
    absDPartial.adjoint = absDPartial :=
  absDPartial_isSelfAdjoint

end ArithCoh.Archimedean.WentworthCircle
end
