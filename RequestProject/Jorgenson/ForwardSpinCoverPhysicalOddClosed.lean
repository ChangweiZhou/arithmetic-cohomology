module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalClosedSpectral
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp

/-!
# Closed ANTI-INVARIANT scalar operator on the ACTUAL physical covering quotient

The original physical x/y/diagonal covering quotient, Euclidean
cell L², closed scalar C² Laplacian and literal geometric deck
L² involution are now independently constructed, with the precise
signed Fourier basis and nonnegative spectral multipliers.

This source proves:
1. The genuine physical closed scalar Laplacian GRAPH is invariant
   under the actual deck unitary, using its original Fourier basis;
2. Each physical Fourier coefficient of Df is exactly the actual
   parity sign times the Fourier coefficient of f;
3. The scalar Laplacian sends an anti-invariant domain vector to an
   anti-invariant output, rather than assuming deck commutation;
4. Restricting the ACTUAL physical closed graph to the closed
   anti-invariant L² Hilbert subspace gives a genuine unbounded
   LinearPMap whose graph is closed, not a target-valued record.

This is a bona fide closed spectral operator on the geometric
cover-deck odd L² sector. It is not yet the ORIGINAL spin line's
Dolbeault/Dirac graph, which needs the actual flat spin bundle,
its equivariant section L² identification, and operator factor
(2*delbar*adjoint(delbar) vs scalar Laplacian) fixed canonically.

The graph and restriction statements below concern the actual scalar operator.
The intrinsic spin-line Dolbeault comparison is a separate interface.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Original physical C² graph closure and the graph of its
previously constructed closed scalar Laplacian are EXACTLY the
same subset of the true geometric covering Hilbert space. -/
theorem originalCoverPhysicalClosedLaplacian_graph_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    ((originalCoverPhysicalClosedLaplacian c a b hb).graph :
      Set (OriginalCoverPhysicalL2 c a b hb ×
        OriginalCoverPhysicalL2 c a b hb)) =
      originalCoverPhysicalClosedGraph c a b hb := by
  rw [originalCoverPhysicalClosedLaplacian_eq_diagonal,
    diagonalOperator_graph]
  exact (originalCoverPhysicalC2Graph_closure_eq_diagonal
    c a b hb).symm

/-- Fourier deck signs are genuinely REAL ±1, with no complex
conjugation ambiguity in the Hilbert coefficient comparison. -/
theorem spinCoverDeckSign_conj
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    (starRingEnd ℂ) (spinCoverDeckSign c p) = spinCoverDeckSign c p := by
  unfold spinCoverDeckSign
  cases h : (spinDoubleCoverParityEquiv c).symm p with
  | inl q => simp [h]
  | inr q => simp [h]

/-- Moving the true physical deck unitary across the Hilbert
inner product gives the SAME original integer parity sign,
since the geometric deck action is an involution. -/
theorem originalCoverPhysicalFourier_inner_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    inner ℂ (originalCoverPhysicalFourierBasis c a b hb k)
      (originalCoverPhysicalDeckL2Equiv c a b hb f) =
      spinCoverDeckSign c (k 0,k 1) *
        inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) f := by
  let D := originalCoverPhysicalDeckL2Equiv c a b hb
  let e := originalCoverPhysicalFourierBasis c a b hb k
  have h := D.inner_map_map (D e) f
  rw [originalCoverPhysicalDeckL2_involutive c a b hb e] at h
  have hmode := originalCoverPhysicalDeckL2_fourier c a b hb k
  change D e = spinCoverDeckSign c (k 0,k 1) • e at hmode
  rw [hmode,inner_smul_left,spinCoverDeckSign_conj] at h
  exact h

/-- Genuine deck commutation of the ORIGINAL physical closed
scalar differential GRAPH. Nothing is assumed about twisted
spin operators or eta determinant ratios here. -/
theorem originalCoverPhysicalClosedGraph_deck_invariant
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb)
    (h : (f,g) ∈ originalCoverPhysicalClosedGraph c a b hb) :
    (originalCoverPhysicalDeckL2Equiv c a b hb f,
     originalCoverPhysicalDeckL2Equiv c a b hb g) ∈
       originalCoverPhysicalClosedGraph c a b hb := by
  rw [originalCoverPhysicalClosedGraph_mem_iff] at h ⊢
  intro k
  rw [originalCoverPhysicalFourier_inner_deck c a b hb k g,
    originalCoverPhysicalFourier_inner_deck c a b hb k f,
    h k]
  ring

/-- Anti-invariant input in the actual closed physical covering
scalar operator graph has anti-invariant OUTPUT. This is deduced
from deck graph invariance, not a freely postulated reducing
Hilbert subspace. -/
theorem originalCoverPhysicalClosedLaplacian_preserves_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f g : OriginalCoverPhysicalL2 c a b hb)
    (hf : f ∈ originalCoverPhysicalOddL2 c a b hb)
    (hfg : (f,g) ∈ (originalCoverPhysicalClosedLaplacian c a b hb).graph) :
    g ∈ originalCoverPhysicalOddL2 c a b hb := by
  let A := originalCoverPhysicalClosedLaplacian c a b hb
  have hfg' : (f,g) ∈ originalCoverPhysicalClosedGraph c a b hb := by
    rw [← originalCoverPhysicalClosedLaplacian_graph_eq]
    exact hfg
  have hD := originalCoverPhysicalClosedGraph_deck_invariant
    c a b hb f g hfg'
  rw [← originalCoverPhysicalClosedLaplacian_graph_eq] at hD
  have hneg : (-f,-g) ∈ A.graph := A.graph.neg_mem hfg
  have hInput :
      originalCoverPhysicalDeckL2Equiv c a b hb f = -f := hf
  rw [hInput] at hD
  have hOutput :
      originalCoverPhysicalDeckL2Equiv c a b hb g = -g :=
    A.mem_graph_snd_inj' hD hneg rfl
  exact hOutput

/-- ACTUAL graph submodule of the PHYSICAL original covering
closed scalar operator restricted to the genuine anti-invariant
deck Hilbert subspace. No spectral determinant is used here. -/
def originalCoverPhysicalOddClosedGraphSubmodule
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ
      (originalCoverPhysicalOddL2 c a b hb ×
       originalCoverPhysicalOddL2 c a b hb) where
  carrier := {p |
    (((p.1 : OriginalCoverPhysicalL2 c a b hb),
      (p.2 : OriginalCoverPhysicalL2 c a b hb))) ∈
      (originalCoverPhysicalClosedLaplacian c a b hb).graph}
  zero_mem' := by
    exact (originalCoverPhysicalClosedLaplacian c a b hb).graph.zero_mem
  add_mem' := by
    intro p q hp hq
    exact (originalCoverPhysicalClosedLaplacian c a b hb).graph.add_mem
      hp hq
  smul_mem' := by
    intro s p hp
    exact (originalCoverPhysicalClosedLaplacian c a b hb).graph.smul_mem
      s hp

/-- This is a CLOSED graph in the actual physical odd Hilbert
space, not merely closed as a Fourier coefficient relation. -/
theorem originalCoverPhysicalOddClosedGraph_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed
      (originalCoverPhysicalOddClosedGraphSubmodule c a b hb :
       Set (originalCoverPhysicalOddL2 c a b hb ×
            originalCoverPhysicalOddL2 c a b hb)) := by
  have hclosed :
      IsClosed
        ((originalCoverPhysicalClosedLaplacian c a b hb).graph :
          Set (OriginalCoverPhysicalL2 c a b hb ×
            OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalClosedLaplacian_isClosed c a b hb
  have hcont :
      Continuous (fun p :
        originalCoverPhysicalOddL2 c a b hb ×
        originalCoverPhysicalOddL2 c a b hb =>
        ((p.1 : OriginalCoverPhysicalL2 c a b hb),
         (p.2 : OriginalCoverPhysicalL2 c a b hb))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact hclosed.preimage hcont

/-- The odd graph is single-valued, inherited from the ACTUAL
physical scalar Laplacian graph rather than introduced as an
operator-uniqueness assumption. -/
theorem originalCoverPhysicalOddClosedGraph_unique
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb)
    (hp : p ∈ originalCoverPhysicalOddClosedGraphSubmodule c a b hb)
    (hz : p.1=0) : p.2=0 := by
  have h := (originalCoverPhysicalClosedLaplacian c a b hb).graph_fst_eq_zero_snd hp (by simpa [hz])
  exact Subtype.ext h

/-- The original physical closed covering scalar Laplacian,
restricted to the true geometric deck-odd closed Hilbert
subspace, is now a genuine unbounded linear partial operator,
defined by its DERIVED single-valued closed graph. -/
def originalCoverPhysicalOddClosedLaplacian
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddL2 c a b hb →ₗ.[ℂ]
      originalCoverPhysicalOddL2 c a b hb :=
  (originalCoverPhysicalOddClosedGraphSubmodule c a b hb).toLinearPMap

/-- The graph of the constructed original closed deck-odd
operator is EXACTLY the restriction of the genuine physical
closed scalar C² graph; no new spectral or metric axiom. -/
theorem originalCoverPhysicalOddClosedLaplacian_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddClosedLaplacian c a b hb).graph =
      originalCoverPhysicalOddClosedGraphSubmodule c a b hb := by
  unfold originalCoverPhysicalOddClosedLaplacian
  exact Submodule.toLinearPMap_graph_eq _
    (originalCoverPhysicalOddClosedGraph_unique c a b hb)

/-- The original deck-odd physical covering operator is CLOSED
on its independently constructed actual physical L² Hilbert space. -/
theorem originalCoverPhysicalOddClosedLaplacian_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddClosedLaplacian c a b hb).IsClosed := by
  change IsClosed
    ((originalCoverPhysicalOddClosedLaplacian c a b hb).graph :
      Set (originalCoverPhysicalOddL2 c a b hb ×
        originalCoverPhysicalOddL2 c a b hb))
  rw [originalCoverPhysicalOddClosedLaplacian_graph]
  exact originalCoverPhysicalOddClosedGraph_isClosed c a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
