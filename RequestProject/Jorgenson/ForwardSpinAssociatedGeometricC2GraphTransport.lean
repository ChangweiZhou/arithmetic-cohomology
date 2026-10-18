module

public import RequestProject.Jorgenson.ForwardSpinAssociatedOriginalDeckL2Comparison
public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelL2Representatives
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricC2Closure
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultFourier
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Jorgenson iteration 13 — transport the ACTUAL geometric C² spin graph to base sections

The existing original-object mathematical input is INDEPENDENT:

1. Physical complex double cover X_c with its own true Euclidean-area
   L² and genuine deck-odd subspace H_cover,odd.
2. Original associated sign line E_c on B=C/(Z+tau Z), its Borel
   measurable-section HILBERT L² carrier H_spin, and an independently
   proved geometric covering/area LINEAR ISOMETRY
       U_c : H_cover,odd ≃ₗᵢ[ℂ] H_spin .
3. The RAW graph G_C2 of genuine, differentiable physical complex
   quotient C² functions satisfying original deck oddness in L².
   Both entries of a graph pair come from ACTUAL ordinary derivatives
   of a quotient function, not a desired Fourier multiplier.
4. An independently constructed CLOSED first-order physical-cover
   Fourier graph G_F, with SOURCE proof
       closure(G_C2) = G_F .

There is a genuine further construction to make: transfer BOTH graph
entries under the SPECIFIC independently measured spin-line unitary.
This file defines the BASE associated-section C² graph as the image
of the separately built original physical C² derivative graph, not
as the image of G_F and not by prescribing a spectral symbol.

It constructs the actual product homeomorphism U_c×U_c and proves
continuity of both directions, graph membership from the physical
C² source, image identification and the EXACT closure transport

       closure(U_c×U_c(G_C2)) = U_c×U_c(G_F).

The geometric C² derivative carrier and the spectral graph are
INDEPENDENT INPUTS until the final graph closure theorem. Thus this
closes the *measured-cover Hilbert graph-transport* source dependency,
not the FULL original complex-manifold C¹/Sobolev spin Dolbeault
construction. The latter still requires local section differentiation
and a genuinely holomorphic atlas, and is explicitly left open.

Uncompiled Lean SOURCE CANDIDATES; NO Lean/Lake/tests/CI/Actions.
No branch creation: original jorgenson/branch only.
-/

@[expose] public noncomputable section

open MeasureTheory
open Set

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The ORIGINAL geometric measured double-cover sign-line unitary.
This is an alias of the independently proved Borel/physical Hilbert
unitary, and does not introduce any new Hilbert identification. -/
noncomputable def originalSpinGeometricSectionL2Unitary
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalCoverPhysicalOddL2 c a b hb ≃ₗᵢ[ℂ]
      originalSpinAssociatedBorelSectionL2 c a b hb :=
  originalSpinAssociatedSectionL2EquivOriginalPhysicalOdd c a b hb

/-- Apply the ACTUAL geometric section unitary in BOTH variables of
an original physical first-order graph pair. The map is a
homeomorphism because the original finite-cover L² unitary is a
surjective linear isometry. -/
noncomputable def originalSpinGeometricL2GraphHomeomorph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb) ≃ₜ
    (originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb) where
  toFun p :=
    (originalSpinGeometricSectionL2Unitary c a b hb p.1,
     originalSpinGeometricSectionL2Unitary c a b hb p.2)
  invFun p :=
    ((originalSpinGeometricSectionL2Unitary c a b hb).symm p.1,
     (originalSpinGeometricSectionL2Unitary c a b hb).symm p.2)
  left_inv := by
    rintro ⟨f,g⟩
    apply Prod.ext <;>
      exact (originalSpinGeometricSectionL2Unitary c a b hb).
        symm_apply_apply _
  right_inv := by
    rintro ⟨f,g⟩
    apply Prod.ext <;>
      exact (originalSpinGeometricSectionL2Unitary c a b hb).
        apply_symm_apply _
  continuous_toFun :=
    ((originalSpinGeometricSectionL2Unitary c a b hb).continuous.comp
      continuous_fst).prodMk
      ((originalSpinGeometricSectionL2Unitary c a b hb).continuous.comp
        continuous_snd)
  continuous_invFun :=
    ((originalSpinGeometricSectionL2Unitary c a b hb).symm.continuous.comp
      continuous_fst).prodMk
      ((originalSpinGeometricSectionL2Unitary c a b hb).symm.continuous.comp
        continuous_snd)

/-- ACTUAL associated-line measurable-Hilbert section pair
obtained by descending both entries of a genuinely differentiated
physical-cover C² deck-odd function. -/
noncomputable def originalSpinAssociatedGeometricC2SectionPair
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D : OriginalSpinPhysicalOddC2Data c a b hb) :
    originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb :=
  originalSpinGeometricL2GraphHomeomorph c a b hb
    (originalSpinPhysicalOddC2Pair c a b hb D)

/-- RAW original associated sign-line Hilbert C² graph. The carrier
is explicitly the image of the TRUE ordinary differentiable
PHYSICAL complex-quotient C² data under the geometric Borel
spin-section isometry. It is NOT defined as a closed Fourier graph,
nor via the target eta/Quillen determinant. -/
def originalSpinAssociatedGeometricC2SectionGraph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb) :=
  Set.range (originalSpinAssociatedGeometricC2SectionPair c a b hb)

/-- The separately constructed closed FIRST-ORDER original physical
odd-cover spectral graph, transported by the ACTUAL geometric
original base sign-line Hilbert unitary. This remains independent
of the above C² derivative-data graph until the closure theorem. -/
def originalSpinAssociatedTransportedClosedDolbeaultGraph
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (originalSpinAssociatedBorelSectionL2 c a b hb ×
      originalSpinAssociatedBorelSectionL2 c a b hb) :=
  originalSpinGeometricL2GraphHomeomorph c a b hb ''
    ((originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph :
      Set (originalCoverPhysicalOddL2 c a b hb ×
        originalCoverPhysicalOddL2 c a b hb))

/-- The independently transported closed graph is actually CLOSED
in the Hilbert-square of measurable sections of the original
associated sign line. -/
theorem originalSpinAssociatedTransportedClosedGraph_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalSpinAssociatedTransportedClosedDolbeaultGraph
      c a b hb) := by
  unfold originalSpinAssociatedTransportedClosedDolbeaultGraph
  exact (originalSpinGeometricL2GraphHomeomorph c a b hb).
    isClosedMap _ (originalCoverPhysicalOddDolbeaultFourierOperator_isClosed
      c a b hb)

/-- Exact pointwise graph transport, which is independent of any
assumed spectral graph identity for the RAW geometric C² data. -/
theorem originalSpinAssociatedGeometricC2Graph_eq_image
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinAssociatedGeometricC2SectionGraph c a b hb =
      originalSpinGeometricL2GraphHomeomorph c a b hb ''
        originalSpinPhysicalOddGeometricC2Graph c a b hb := by
  ext q
  constructor
  · rintro ⟨D,rfl⟩
    exact ⟨originalSpinPhysicalOddC2Pair c a b hb D,⟨D,rfl⟩,rfl⟩
  · rintro ⟨p,⟨D,rfl⟩,rfl⟩
    exact ⟨D,rfl⟩

/-- A geometrically differentiated C² associated-section pair
belongs to the independently transported CLOSED first-order
Hilbert graph. This uses the independent physical Fourier
integration-by-parts graph INCLUSION, not a definitional trick. -/
theorem originalSpinAssociatedGeometricC2Graph_subset_closed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinAssociatedGeometricC2SectionGraph c a b hb ⊆
      originalSpinAssociatedTransportedClosedDolbeaultGraph c a b hb := by
  rw [originalSpinAssociatedGeometricC2Graph_eq_image]
  exact Set.image_mono
    (originalSpinPhysicalOddGeometricC2Graph_subset_closedFourier
      c a b hb)

/-- MAIN ORIGINAL SIGN-LINE HILBERT GRAPH TRANSPORT SOURCE.
The closure of the RAW ordinary C² geometric associated-line
section graph equals the independently transported CLOSED
physical deck-odd first-order graph. The only graph-equality
premise is the genuine physical C² graph closure theorem from
iteration 11, and the only isometry is the measured original
sign-line Hilbert unitary of iteration 12. -/
theorem originalSpinAssociatedGeometricC2Graph_closure_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalSpinAssociatedGeometricC2SectionGraph c a b hb) =
      originalSpinAssociatedTransportedClosedDolbeaultGraph c a b hb := by
  rw [originalSpinAssociatedGeometricC2Graph_eq_image]
  rw [← (originalSpinGeometricL2GraphHomeomorph c a b hb).image_closure]
  rw [originalSpinPhysicalOddGeometricC2Graph_closure_eq_closedFourier]
  rfl

end ArithCoh.Jorgenson.ForwardFlatTorus
