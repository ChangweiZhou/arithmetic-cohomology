module

public import RequestProject.Jorgenson.ForwardSpinAssociatedGeometricC2GraphTransport
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourier
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Jorgenson iteration 13 — genuine CLOSED spin-section Hilbert operator from C² closure

A source theorem in the preceding module independently transports
the ACTUAL physical-cover ordinary differentiated C² graph to the
measured original sign-associated section Hilbert space H_spin,
through the separately proved geometric isometry U. Its source
proof establishes

 closure(raw associated C² derivative graph)
     = U×U(graph(closed physical odd first-order Fourier operator)).

Here that transported right-hand side is made into a genuine
CLOSED COMPLEX-LINEAR GRAPH and, using the independently proved
single-valuedness of the physical operator, a bona fide CLOSED
unbounded partial-linear-map operator on H_spin.

The carrier is constructed by pulling back actual graph membership
along U.symm in BOTH entries. The proof of linearity, uniqueness,
closedness and the graph equality invokes only:
  - the old original physical odd closed Hilbert operator graph;
  - the actual measured Borel spin-section unitary of iteration 12;
  - the genuine physical C² derivative closure theorem of iteration 11.

Thus this constructs an honest closed operator with an original
geometric C² COVER source core, not a target scalar eta determinant
nor a new arbitrary first-order graph axiom.

IMPORTANT OPEN DISTINCTION: this operator is the transport of the
geometric COVER differential closure. A further comparison is still
needed with a LOCALLY DEFINED base spin-line ∂bar using its own
holomorphic atlas and C¹/C²/Sobolev section sheaf. The Hilbert
adjoint and 4∂bar*∂bar versus independent scalar Laplacian are
also not proved here; they remain J09d3b3b2.

NO Lean/Lake build/tests/CI/Actions, original jorgenson/branch only.
All declarations are UNCOMPILED proof source candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open Set

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- Inverse of the TRUE measured original sign-line Hilbert
unitary in EACH of two coordinates of a Hilbert operator graph. -/
noncomputable def originalSpinSectionL2PairToPhysical
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb) :
    originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb :=
  (((originalSpinGeometricSectionL2Unitary c a b hb).symm p.1),
   ((originalSpinGeometricSectionL2Unitary c a b hb).symm p.2))

/-- ORIGINAL associated spin-line CLOSED first-order Hilbert graph.
The carrier is the genuine measured pullback of the independently
constructed original physical-cover C²-closed odd graph, not a
free declaration that an operator has the desired spectrum. -/
noncomputable def originalSpinAssociatedClosedDolbeaultSubmodule
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ (originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb) where
  carrier := {p |
    originalSpinSectionL2PairToPhysical c a b hb p ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph}
  zero_mem' := by
    change originalSpinSectionL2PairToPhysical c a b hb (0,0) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
    simpa [originalSpinSectionL2PairToPhysical] using
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph.zero_mem
  add_mem' := by
    intro p q hp hq
    change originalSpinSectionL2PairToPhysical c a b hb (p+q) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
    have hsum :
        originalSpinSectionL2PairToPhysical c a b hb (p+q) =
          originalSpinSectionL2PairToPhysical c a b hb p +
            originalSpinSectionL2PairToPhysical c a b hb q := by
      apply Prod.ext <;> simp [originalSpinSectionL2PairToPhysical, map_add]
    rw [hsum]
    exact (originalCoverPhysicalOddDolbeaultFourierOperator
      c a b hb).graph.add_mem hp hq
  smul_mem' := by
    intro r p hp
    change originalSpinSectionL2PairToPhysical c a b hb (r • p) ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
    have hsmul :
        originalSpinSectionL2PairToPhysical c a b hb (r • p) =
          r • originalSpinSectionL2PairToPhysical c a b hb p := by
      apply Prod.ext <;> simp [originalSpinSectionL2PairToPhysical, map_smul]
    rw [hsmul]
    exact (originalCoverPhysicalOddDolbeaultFourierOperator
      c a b hb).graph.smul_mem r hp

/-- The independently transported closed Hilbert set graph
coincides with the NEW actual complex-linear graph submodule,
using the inverse equations of the ORIGINAL sign-line isometry. -/
theorem originalSpinAssociatedClosedDolbeaultSubmodule_coe
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalSpinAssociatedClosedDolbeaultSubmodule c a b hb :
      Set (originalSpinAssociatedBorelSectionL2 c a b hb ×
        originalSpinAssociatedBorelSectionL2 c a b hb)) =
      originalSpinAssociatedTransportedClosedDolbeaultGraph c a b hb := by
  ext p
  constructor
  · intro hp
    refine ⟨originalSpinSectionL2PairToPhysical c a b hb p, hp, ?_⟩
    apply Prod.ext
    · exact (originalSpinGeometricSectionL2Unitary c a b hb).
        apply_symm_apply p.1
    · exact (originalSpinGeometricSectionL2Unitary c a b hb).
        apply_symm_apply p.2
  · rintro ⟨q,hq,himage⟩
    have hq' :
        originalSpinSectionL2PairToPhysical c a b hb
          (originalSpinGeometricL2GraphHomeomorph c a b hb q) = q := by
      rcases q with ⟨f,g⟩
      apply Prod.ext <;>
        exact (originalSpinGeometricSectionL2Unitary c a b hb).
          symm_apply_apply _
    change originalSpinSectionL2PairToPhysical c a b hb p ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
    rw [← himage, hq']
    exact hq

/-- This ORIGINAL spin-section Hilbert graph is CLOSED because
its inverse-image in the real physical-cover odd Hilbert square
is a separately constructed closed graph. There is no
automatic closure assumption on the spin differential. -/
theorem originalSpinAssociatedClosedDolbeaultSubmodule_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalSpinAssociatedClosedDolbeaultSubmodule c a b hb :
      Set (originalSpinAssociatedBorelSectionL2 c a b hb ×
        originalSpinAssociatedBorelSectionL2 c a b hb)) := by
  change IsClosed
    (originalSpinSectionL2PairToPhysical c a b hb ⁻¹'
      ((originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph :
        Set (originalCoverPhysicalOddL2 c a b hb ×
          originalCoverPhysicalOddL2 c a b hb)))
  have hcont : Continuous
      (originalSpinSectionL2PairToPhysical c a b hb) :=
    (((originalSpinGeometricSectionL2Unitary c a b hb).symm.continuous).comp
      continuous_fst).prodMk
    (((originalSpinGeometricSectionL2Unitary c a b hb).symm.continuous).comp
      continuous_snd)
  exact (originalCoverPhysicalOddDolbeaultFourierOperator_isClosed
    c a b hb).preimage hcont

/-- Genuine SINGLE-VALUEDNESS follows from that of the old
physical-cover first-order differential graph. -/
theorem originalSpinAssociatedClosedDolbeaultSubmodule_unique
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb)
    (hp : p ∈ originalSpinAssociatedClosedDolbeaultSubmodule c a b hb)
    (hz : p.1=0) : p.2=0 := by
  let U := originalSpinGeometricSectionL2Unitary c a b hb
  let q := originalSpinSectionL2PairToPhysical c a b hb p
  have hq : q ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := hp
  have hzero : q.1=0 := by
    dsimp [q,originalSpinSectionL2PairToPhysical]
    rw [hz]
    exact map_zero U.symm
  have htarget :=
    originalCoverPhysicalOddDolbeaultFourierGraph_unique c a b hb q
      (by rwa [originalCoverPhysicalOddDolbeaultFourierOperator_graph]
        at hq) hzero
  have h := congrArg U htarget
  simpa [q,originalSpinSectionL2PairToPhysical] using h

/-- Actual closed, possibly unbounded, linear partial operator
on the ORIGINAL associated-sign MEASURABLE SECTION L² Hilbert
space, defined from the true geometric C² closure graph above. -/
noncomputable def originalSpinAssociatedClosedDolbeaultOperator
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinAssociatedBorelSectionL2 c a b hb →ₗ.[ℂ]
      originalSpinAssociatedBorelSectionL2 c a b hb :=
  (originalSpinAssociatedClosedDolbeaultSubmodule c a b hb).toLinearPMap

theorem originalSpinAssociatedClosedDolbeaultOperator_graph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalSpinAssociatedClosedDolbeaultOperator c a b hb).graph =
      originalSpinAssociatedClosedDolbeaultSubmodule c a b hb := by
  unfold originalSpinAssociatedClosedDolbeaultOperator
  exact Submodule.toLinearPMap_graph_eq _
    (originalSpinAssociatedClosedDolbeaultSubmodule_unique c a b hb)

/-- The ACTUAL associated-spin measurable Hilbert first-order
partial operator has a CLOSED graph. -/
theorem originalSpinAssociatedClosedDolbeaultOperator_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalSpinAssociatedClosedDolbeaultOperator c a b hb).IsClosed := by
  rw [LinearPMap.IsClosed,originalSpinAssociatedClosedDolbeaultOperator_graph]
  exact originalSpinAssociatedClosedDolbeaultSubmodule_isClosed c a b hb

/-- MAIN C² GEOMETRIC SOURCE CORE ENDPOINT on the ORIGINAL
associated-sign Hilbert section space. The raw graph of
differentiated original physical-cover C² odd functions,
mapped to the ACTUAL Borel sign-associated section space,
is a graph core for the new CLOSED operator; no Fourier
eigenvalue was prescribed to the C² derivative data. -/
theorem originalSpinAssociatedGeometricC2Graph_isCore
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalSpinAssociatedGeometricC2SectionGraph c a b hb) =
      (originalSpinAssociatedClosedDolbeaultOperator c a b hb).graph := by
  rw [originalSpinAssociatedClosedDolbeaultOperator_graph,
    originalSpinAssociatedClosedDolbeaultSubmodule_coe]
  exact originalSpinAssociatedGeometricC2Graph_closure_eq c a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
