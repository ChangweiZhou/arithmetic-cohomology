module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalDolbeaultFourier
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddClosed
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.Ring

/-!
# Jorgenson J09d3: CLOSED first-order Fourier operator on the ACTUAL odd cover L²

The old original sign-line work constructs the physical
x/y/diagonal complex double-cover quotient X_c, a genuine
normalized Euclidean-period quotient L², its physical deck
TRANSLATION unitary D_c, and the closed anti-invariant Hilbert
subspace

    L²_odd(X_c) := {f | D_c f=-f}.

The preceding source independently constructs a DENSELY
DEFINED CLOSED first-order physical Wirtinger FOURIER
operator on the whole actual L²(X_c), with multiplier

  sigma_physical(k)=sigma_dbar(reduced tau,k)/L_c,
  4*|sigma_physical(k)|²=lambda_physical(k).

Here the genuine geometric deck action and this first-order
spectral graph are proved to commute, coefficient by
coefficient using the previously established ACTUAL
physical Fourier eigenbasis of D_c. Thus the graph
restricts to the old CLOSED anti-invariant physical Hilbert
subspace and defines a CLOSED linear partial operator
on true geometric deck-odd L². Its graph is the restricted
original first-order spectral graph, not a freely named
spin determinant value.

This is a real analytic J09d3 source advancement, BUT:
the remaining first-order GEOMETRIC C¹ associated-line dbar
operator and its adjoint must still be constructed and proved
unitarily equal to this spectral operator. That last graph
identification is NOT asserted by the source here. Nor is a
canonical Quillen/Serre determinant-line frame constructed.

No Lean/Lake compilation, tests, GitHub Actions, CI, branches.
All declarations are UNCOMPILED Lean proof candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Actual first-order physical Fourier spectral GRAPH
is invariant under the true geometric index-two deck
translation on ORIGINAL Euclidean physical cover L². -/
theorem originalCoverPhysicalDolbeaultFourierGraph_deck_invariant
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb)
    (h : (f,g) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph) :
    (originalCoverPhysicalDeckL2Equiv c a b hb f,
     originalCoverPhysicalDeckL2Equiv c a b hb g) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph := by
  rw [originalCoverPhysicalDolbeaultFourierOperator_graph] at h ⊢
  intro k
  rw [originalCoverPhysicalFourier_inner_deck c a b hb k g,
    originalCoverPhysicalFourier_inner_deck c a b hb k f,
    h k]
  ring

/-- The physical first-order spectral graph maps TRUE
deck-odd Hilbert vectors to genuine deck-odd outputs,
rather than merely satisfying a formal parity label. -/
theorem originalCoverPhysicalDolbeaultFourier_preserves_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb)
    (hf : f ∈ originalCoverPhysicalOddL2 c a b hb)
    (hfg : (f,g) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph) :
    g ∈ originalCoverPhysicalOddL2 c a b hb := by
  let A := originalCoverPhysicalDolbeaultFourierOperator c a b hb
  have hD := originalCoverPhysicalDolbeaultFourierGraph_deck_invariant
    c a b hb f g hfg
  have hneg : (-f,-g) ∈ A.graph := A.graph.neg_mem hfg
  have hInput :
      originalCoverPhysicalDeckL2Equiv c a b hb f=-f := hf
  rw [hInput] at hD
  have hOutput :
      originalCoverPhysicalDeckL2Equiv c a b hb g=-g :=
    A.mem_graph_snd_inj' hD hneg rfl
  exact hOutput

/-- ORIGINAL first-order Fourier graph restricted to the
genuine geometric deck-odd Hilbert subspace of the actual
physical double cover. Both source and target are original
odd L² vectors, not a formal half-characteristic sequence. -/
def originalCoverPhysicalOddDolbeaultFourierGraph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ
      (originalCoverPhysicalOddL2 c a b hb ×
       originalCoverPhysicalOddL2 c a b hb) where
  carrier := {p |
    (((p.1 : OriginalCoverPhysicalL2 c a b hb),
      (p.2 : OriginalCoverPhysicalL2 c a b hb))) ∈
      (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph}
  zero_mem' := by
    exact (originalCoverPhysicalDolbeaultFourierOperator c a b hb).
      graph.zero_mem
  add_mem' := by
    intro p q hp hq
    exact (originalCoverPhysicalDolbeaultFourierOperator c a b hb).
      graph.add_mem hp hq
  smul_mem' := by
    intro s p hp
    exact (originalCoverPhysicalDolbeaultFourierOperator c a b hb).
      graph.smul_mem s hp

/-- This is an ACTUAL CLOSED graph in the genuine physical
deck-odd Hilbert subspace, by preimage of the independently
proved closed first-order original-cover Fourier graph. -/
theorem originalCoverPhysicalOddDolbeaultFourierGraph_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed
      (originalCoverPhysicalOddDolbeaultFourierGraph c a b hb :
       Set (originalCoverPhysicalOddL2 c a b hb ×
            originalCoverPhysicalOddL2 c a b hb)) := by
  have hclosed :
      IsClosed
        ((originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph :
          Set (OriginalCoverPhysicalL2 c a b hb ×
            OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalDolbeaultFourierOperator_isClosed c a b hb
  have hcont :
      Continuous (fun p :
        originalCoverPhysicalOddL2 c a b hb ×
        originalCoverPhysicalOddL2 c a b hb =>
        ((p.1 : OriginalCoverPhysicalL2 c a b hb),
         (p.2 : OriginalCoverPhysicalL2 c a b hb))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact hclosed.preimage hcont

/-- The odd original first-order graph is single-valued
because the full diagonal physical cover graph is already
the graph of an independently constructed operator. -/
theorem originalCoverPhysicalOddDolbeaultFourierGraph_unique
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb)
    (hp : p ∈ originalCoverPhysicalOddDolbeaultFourierGraph c a b hb)
    (hz : p.1=0) : p.2=0 := by
  have h :=
    (originalCoverPhysicalDolbeaultFourierOperator c a b hb).
      graph_fst_eq_zero_snd hp (by simpa [hz])
  exact Subtype.ext h

/-- ORIGINAL closed first-order Fourier operator on
the actual anti-invariant PHYSICAL double-cover Hilbert
space, defined only from its independently constructed
source graph and proved single-valuedness. -/
def originalCoverPhysicalOddDolbeaultFourierOperator
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddL2 c a b hb →ₗ.[ℂ]
      originalCoverPhysicalOddL2 c a b hb :=
  (originalCoverPhysicalOddDolbeaultFourierGraph c a b hb).
    toLinearPMap

/-- The odd first-order operator's graph is EXACTLY the
restriction of the genuine physical cover spectral graph,
rather than a separately chosen norm or determinant. -/
theorem originalCoverPhysicalOddDolbeaultFourierOperator_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddDolbeaultFourierOperator
      c a b hb).graph =
    originalCoverPhysicalOddDolbeaultFourierGraph c a b hb := by
  unfold originalCoverPhysicalOddDolbeaultFourierOperator
  exact Submodule.toLinearPMap_graph_eq _
    (originalCoverPhysicalOddDolbeaultFourierGraph_unique c a b hb)

/-- The actual geometric deck-odd Fourier first-order
spectral partial operator is CLOSED. Its mathematical
limitation is geometric C¹/associated spin-line
realization, which remains a separately logged gap. -/
theorem originalCoverPhysicalOddDolbeaultFourierOperator_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddDolbeaultFourierOperator
      c a b hb).IsClosed := by
  change IsClosed
    ((originalCoverPhysicalOddDolbeaultFourierOperator
      c a b hb).graph :
      Set (originalCoverPhysicalOddL2 c a b hb ×
        originalCoverPhysicalOddL2 c a b hb))
  rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph]
  exact originalCoverPhysicalOddDolbeaultFourierGraph_isClosed c a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
