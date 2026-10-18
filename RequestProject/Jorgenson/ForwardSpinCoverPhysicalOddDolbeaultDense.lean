module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGraphProjection
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourier
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Closure

/-!
# Jorgenson iteration 13 — dense domain of the ACTUAL physical odd first-order operator

The original full physical complex-cover Fourier first-order
partial operator was independently proved densely defined.
Its closed DECK-ODD restriction was constructed later, but a
restriction of a densely defined operator to a closed subspace
is NOT automatically densely defined without a domain
invariance/projection theorem.

The ORIGINAL geometric physical deck unitary commutes with the
FULL first-order graph (previous source theorem). Therefore
the TRUE continuous complex-linear physical deck-odd
projection P_-(f)=(f-Deck(f))/2 sends any graph pair (f,g) of
the full operator to another full graph pair (P_-f,P_-g)
whose entries are in the actual old deck-odd Hilbert L².
This yields a graph pair of the previously constructed
closed ODD first-order operator.

In particular P_- maps the dense full operator DOMAIN
into the odd operator DOMAIN. Since it is continuous and
SURJECTIVE onto the actual physical odd Hilbert subspace,
the odd operator domain is DENSE.

This is the exact functional-analytic hypothesis needed
to construct the standard UNBOUNDED Hilbert adjoint of the
operator on the genuine original associated-sign line
under the separately proved geometric section L² unitary.
No false generic assertion that every closed operator has
dense domain is made.

Uncompiled Lean SOURCE CANDIDATES. No Lean/Lake/tests/CI/Actions.
Original jorgenson/branch only.
-/

@[expose] public noncomputable section

open MeasureTheory
open Set

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine continuous physical deck-ODD Hilbert projection
commutes with the complete closed FIRST-ORDER physical Fourier
GRAPH. Both outputs are actual physical complex-cover
Euclidean-area L², not synthetic Fourier parity vectors. -/
theorem originalSpinPhysicalOddProjection_preserves_dolbeault_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb)
    (hfg : (f,g) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph) :
    (originalSpinPhysicalOddProjectionLinear c a b hb f,
     originalSpinPhysicalOddProjectionLinear c a b hb g) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
  let A := originalCoverPhysicalDolbeaultFourierOperator c a b hb
  let D := originalCoverPhysicalDeckL2Equiv c a b hb
  have hDeck : (D f,D g) ∈ A.graph :=
    originalCoverPhysicalDolbeaultFourierGraph_deck_invariant
      c a b hb f g hfg
  have hDiff : (f-D f,g-D g) ∈ A.graph :=
    A.graph.sub_mem hfg hDeck
  have hScaled :
      ((1/2 : ℂ) • (f-D f),(1/2 : ℂ) • (g-D g)) ∈ A.graph := by
    simpa only [Prod.smul_fst,Prod.smul_snd] using
      A.graph.smul_mem (1/2 : ℂ) hDiff
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph]
  change
    ((originalCoverPhysicalOddPart c a b hb f :
        OriginalCoverPhysicalL2 c a b hb),
     (originalCoverPhysicalOddPart c a b hb g :
        OriginalCoverPhysicalL2 c a b hb)) ∈ A.graph
  exact hScaled

/-- The actual physical deck-odd projection maps the
original FULL dense first-order operator domain into
the domain of the genuine CLOSED odd first-order operator.
This is derived from its graph invariance. -/
theorem originalSpinPhysicalOddProjection_maps_dolbeault_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb)
    (hf : f ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).domain) :
    originalSpinPhysicalOddProjectionLinear c a b hb f ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).domain := by
  obtain ⟨g,hfg⟩ :=
    (LinearPMap.mem_domain_iff).mp hf
  exact LinearPMap.mem_domain_of_mem_graph
    (originalSpinPhysicalOddProjection_preserves_dolbeault_graph
      c a b hb f g hfg)

/-- The ORIGINAL physical first-order Dolbeault Fourier
operator on true geometric deck-odd covering L² has
DENSE DOMAIN. Project the FULL operator's already
proved dense domain through the ACTUAL continuous
surjective physical deck-odd projection, whose
image has been proved to lie in the odd operator domain. -/
theorem originalCoverPhysicalOddDolbeaultFourierOperator_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense
      ((originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).domain :
        Set (originalCoverPhysicalOddL2 c a b hb)) := by
  let E := OriginalCoverPhysicalL2 c a b hb
  let H := originalCoverPhysicalOddL2 c a b hb
  let A := originalCoverPhysicalDolbeaultFourierOperator c a b hb
  let T := originalCoverPhysicalOddDolbeaultFourierOperator c a b hb
  let P := originalSpinPhysicalOddProjectionLinear c a b hb
  have hFull : Dense (A.domain : Set E) :=
    originalCoverPhysicalDolbeaultFourierOperator_dense_domain c a b hb
  have hMap : P '' (A.domain : Set E) ⊆ (T.domain : Set H) := by
    rintro _ ⟨f,hf,rfl⟩
    exact originalSpinPhysicalOddProjection_maps_dolbeault_domain
      c a b hb f hf
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro f
  have hfl : (f.val : E) ∈ closure (A.domain : Set E) := by
    rw [hFull.closure_eq]
    trivial
  have hProjected :
      P (f.val : E) ∈ closure (P '' (A.domain : Set E)) :=
    (image_closure_subset_closure_image
      (originalSpinPhysicalOddProjectionLinear_continuous c a b hb))
      ⟨f.val,hfl,rfl⟩
  have hTarget :
      P (f.val : E) ∈ closure (T.domain : Set H) :=
    (closure_mono hMap) hProjected
  rw [originalSpinPhysicalOddProjectionLinear_of_odd] at hTarget
  exact hTarget

end ArithCoh.Jorgenson.ForwardFlatTorus
