module

public import RequestProject.Jorgenson.ForwardSpinAssociatedClosedDolbeaultFromC2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddDolbeaultDense
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Closure

/-!
# Jorgenson iteration 13 — TRUE Hilbert adjoint on the measured original spin line

The previous source builds an actual CLOSED first-order partial
operator on the ORIGINAL measurable Hermitian sign-associated
section Hilbert space, with C² geometric physical-cover core.
The original physical-cover odd Fourier differential has a
separately proved dense domain (not automatic from closedness).

For a closed unbounded operator on Hilbert space the formal
adjoint cannot be defined by a pointwise conjugate multiplier
alone. One must prove density of the original operator DOMAIN,
then use a Hilbert adjoint whose domain consists of precisely
the section vectors y for which x↦⟪y, D x⟫ is bounded on
the domain. This is available in Mathlib as
  LinearPMap.adjoint,
  LinearPMap.mem_adjoint_domain_iff,
  LinearPMap.adjoint_isFormalAdjoint,
  LinearPMap.adjoint_isClosed.

This file proves density of the actual original spin-section
operator domain by transporting the INDEPENDENT physical odd
domain density through the BOREL geometrically derived
unitary U_c. Only then does it construct the genuine standard
unbounded Hilbert adjoint, prove its exact domain criterion,
the Green/adjoint pairing identity, and closedness.

This is not yet the spectral identification
   4 * D† D = old original closed odd scalar Laplacian:
that requires a further comparison of the composite operator
domains, original Kähler/metric factor, and the old separately
constructed scalar graph. Its mathematical status remains OPEN.

Likewise, identifying D with the intrinsic local holomorphic
spin-line Dolbeault operator requires the global smooth/
holomorphic section sheaf (J09d2c6b), which is still OPEN.
The input closed D is the measured spin-line transport of the
independently differentiated geometric physical C² closure.

No Lean/Lake build, tests, CI, GitHub Actions or new branch.
UNCOMPILED Lean source proof candidates only.
-/

@[expose] public noncomputable section

open MeasureTheory
open Set

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine original-cover first-order odd Hilbert operator
domain maps into the ORIGINAL associated-sign Hilbert first-order
operator domain under the independently measured covering unitary. -/
theorem originalSpinGeometricUnitary_maps_physicalDolbeault_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalCoverPhysicalOddL2 c a b hb)
    (hf : f ∈
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).domain) :
    originalSpinGeometricSectionL2Unitary c a b hb f ∈
      (originalSpinAssociatedClosedDolbeaultOperator c a b hb).domain := by
  obtain ⟨g,hfg⟩ := (LinearPMap.mem_domain_iff).mp hf
  have hSpin :
      (originalSpinGeometricSectionL2Unitary c a b hb f,
       originalSpinGeometricSectionL2Unitary c a b hb g) ∈
        (originalSpinAssociatedClosedDolbeaultOperator c a b hb).graph := by
    rw [originalSpinAssociatedClosedDolbeaultOperator_graph]
    change originalSpinSectionL2PairToPhysical c a b hb
      (originalSpinGeometricSectionL2Unitary c a b hb f,
       originalSpinGeometricSectionL2Unitary c a b hb g) ∈
        (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph
    simpa [originalSpinSectionL2PairToPhysical] using hfg
  exact LinearPMap.mem_domain_of_mem_graph hSpin

/-- Crucial DENSITY theorem for the actual measured original
sign-associated spin-line closed operator. This is the
nontrivial hypothesis needed by Mathlib's genuine unbounded
Hilbert adjoint: project old full Fourier domain onto physical
odd space, then transport via the separately constructed
original two-sheet geometric Hilbert unitary. -/
theorem originalSpinAssociatedClosedDolbeaultOperator_dense_domain
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Dense
      ((originalSpinAssociatedClosedDolbeaultOperator
        c a b hb).domain :
        Set (originalSpinAssociatedBorelSectionL2 c a b hb)) := by
  let H := originalCoverPhysicalOddL2 c a b hb
  let K := originalSpinAssociatedBorelSectionL2 c a b hb
  let U := originalSpinGeometricSectionL2Unitary c a b hb
  let T := originalCoverPhysicalOddDolbeaultFourierOperator c a b hb
  let A := originalSpinAssociatedClosedDolbeaultOperator c a b hb
  have hPhysical : Dense (T.domain : Set H) :=
    originalCoverPhysicalOddDolbeaultFourierOperator_dense_domain c a b hb
  have hDomain : U '' (T.domain : Set H) ⊆ (A.domain : Set K) := by
    rintro _ ⟨f,hf,rfl⟩
    exact originalSpinGeometricUnitary_maps_physicalDolbeault_domain
      c a b hb f hf
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro y
  have hfy : U.symm y ∈ closure (T.domain : Set H) := by
    rw [hPhysical.closure_eq]
    trivial
  have hMapped : U (U.symm y) ∈
      closure (U '' (T.domain : Set H)) :=
    (image_closure_subset_closure_image U.continuous)
      ⟨U.symm y,hfy,rfl⟩
  have hTarget : U (U.symm y) ∈ closure (A.domain : Set K) :=
    (closure_mono hDomain) hMapped
  rwa [U.apply_symm_apply] at hTarget

/-- The ACTUAL sign-associated section L² is a COMPLETE HILBERT
space: it is a previously proved CLOSED submodule of the
independently constructed original two-sheet Euclidean-area Lp.
This instance is essential for invoking the genuine maximal
Hilbert adjoint, and is not inferred from the closedness of
an arbitrary graph. -/
noncomputable instance originalSpinAssociatedBorelSectionL2_completeSpace
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompleteSpace (originalSpinAssociatedBorelSectionL2 c a b hb) := by
  letI : IsClosed
      (originalSpinAssociatedBorelSectionL2 c a b hb :
        Set (Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb))) :=
    originalSpinAssociatedBorelSectionL2_isClosed c a b hb
  infer_instance

/-- The ORIGINAL sign-associated first-order Hilbert adjoint,
NOT an assumed complex-conjugate Fourier multiplier. Mathlib
constructs its true maximal domain from the boundedness
of the adjoint pairing on the densely-defined source domain. -/
noncomputable def originalSpinAssociatedClosedDolbeaultHilbertAdjoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinAssociatedBorelSectionL2 c a b hb →ₗ.[ℂ]
      originalSpinAssociatedBorelSectionL2 c a b hb :=
  (originalSpinAssociatedClosedDolbeaultOperator c a b hb).adjoint

/-- The TRUE Hilbert adjoint DOMAIN of the original
associated-spin closed operator consists exactly of
section L² vectors y for which the functional
   x ↦ inner_ℂ(y, D x)
is continuous on the genuine dense operator domain.
No spectral eigenvalue characterization is presumed. -/
theorem originalSpinAssociatedHilbertAdjoint_mem_domain_iff
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : originalSpinAssociatedBorelSectionL2 c a b hb) :
    y ∈ (originalSpinAssociatedClosedDolbeaultHilbertAdjoint
      c a b hb).domain ↔
      Continuous
        ((innerₛₗ ℂ y).comp
          (originalSpinAssociatedClosedDolbeaultOperator c a b hb).toFun) :=
  Iff.rfl

/-- GENUINE first-order ORIGINAL spin-line GREEN/ADJOINT
identity on the proper unbounded domains. It follows
from Mathlib's Hilbert adjoint theorem ONLY AFTER
the geometric spin-section operator domain was
independently proved dense above. -/
theorem originalSpinAssociatedHilbertAdjoint_green
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : (originalSpinAssociatedClosedDolbeaultOperator
      c a b hb).domain)
    (g : (originalSpinAssociatedClosedDolbeaultHilbertAdjoint
      c a b hb).domain) :
    inner ℂ
      ((originalSpinAssociatedClosedDolbeaultOperator c a b hb) f)
      (g : originalSpinAssociatedBorelSectionL2 c a b hb) =
    inner ℂ (f : originalSpinAssociatedBorelSectionL2 c a b hb)
      ((originalSpinAssociatedClosedDolbeaultHilbertAdjoint
        c a b hb) g) := by
  have hFormal :=
    LinearPMap.adjoint_isFormalAdjoint
      (originalSpinAssociatedClosedDolbeaultOperator_dense_domain
        c a b hb)
  exact hFormal.symm f g

/-- The standard Hilbert adjoint of this true original
geometric measurable sign-line densely defined first-order
operator has a CLOSED graph. This is a genuine unbounded
operator theorem, not an eta determinant normalization. -/
theorem originalSpinAssociatedHilbertAdjoint_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (originalSpinAssociatedClosedDolbeaultHilbertAdjoint
      c a b hb).IsClosed :=
  LinearPMap.adjoint_isClosed
    (originalSpinAssociatedClosedDolbeaultOperator_dense_domain c a b hb)

end ArithCoh.Jorgenson.ForwardFlatTorus
