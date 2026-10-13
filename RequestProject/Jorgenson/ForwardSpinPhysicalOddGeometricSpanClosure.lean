module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGraphProjection
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricModeCore
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Tactic.Module

/-!
# J09d3b2: the ACTUAL odd geometric C² dbar eigenpairs generate the CLOSED Fourier graph

This theorem combines genuinely INDEPENDENT producers:

- The physical x/y/diagonal covering quotient, normalized
  Euclidean L² Hilbert basis and actual deck translation unitary.
- The original continuous C² Wirtinger differential defined from
  literal first derivatives on the physical complex quotient.
- The real-Fourier integration-by-parts proof identifying every
  geometric C² dbar pair's coefficients with the independently
  constructed physical first-order symbol.
- The proof that EACH original spin-odd physical Fourier mode has
  an ACTUAL physical quotient C² representative with exactly the
  true first-order dbar Fourier eigenpair in geometric L².
- The old independently proved FULL original physical Fourier
  Hilbert first-order diagonal graph FINITE EIGENPAIR CORE.
- The genuine continuous physical DECK-ODD projection which kills
  the old even sector and fixes exactly the old odd sector, using
  the global x/y/diagonal covering parity equivalence.

The closed odd graph is the closure of the COMPLEX LINEAR SPAN
of ACTUAL C² geometric odd dbar pairs. This is a substantive
graph-core comparison, not a definition of the geometric
differential by a desired Fourier multiplier.

This does NOT YET prove that the raw set of all geometric C²
odd pairs is itself closed under addition/scalar multiplication.
Therefore we state the theorem exactly as:

 closure( span(geometric_odd_C²_graph) )
      = (independently_constructed_closed_odd_dbar_Fourier_operator).graph

To conclude closure(raw_geometric_C²_graph) equals the same
operator graph, separately prove that the raw C² carrier is a
complex linear subspace (actual first/second derivatives add
and scale). The true spin-line Sobolev closed operator and
Hilbert adjoint are still OPEN and not claimed.

NO Lean/Lake compilation, tests, CI/Actions or new branch.
All results are UNCOMPILED source-level proof candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The range of genuine original twisted odd Fourier dbar
eigenpairs is contained in the ACTUAL geometric physical
quotient C² dbar graph, by independently constructed
literal HasDerivAt representatives. -/
theorem originalSpinOddFiniteModes_subset_geometric
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set.range (originalSpinPhysicalOddDolbeaultEigenpair c a b hb) ⊆
      originalSpinPhysicalOddGeometricC2Graph c a b hb := by
  rintro _ ⟨p,rfl⟩
  exact originalSpinPhysicalOddModePair_mem_geometricC2 c a b hb p

/-- Project the entire FULL original physical Fourier
eigenpair span through the independently constructed
continuous, linear physical deck-odd projection. By the
true x/y/diagonal parity/shear equivalence, its image
is contained in the span of genuine geometric original
spin-odd Fourier eigenpairs. -/
theorem originalSpinOddProjection_fullFiniteSpan_subset_oddFiniteSpan
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ
      (Set.range
        (originalSpinPhysicalFullDolbeaultEigenpair c a b hb))) ≤
    (Submodule.span ℂ
      (Set.range
        (originalSpinPhysicalOddDolbeaultEigenpair c a b hb))).comap
      (originalSpinPhysicalOddPairProjectionLinear c a b hb) := by
  apply Submodule.span_le.mpr
  rintro q ⟨k,rfl⟩
  exact originalSpinPhysicalOddPairProjection_full_basis c a b hb k

/-- The true original geometric Hilbert dbar graph's linear
span remains inside the independent CLOSED spectral odd
graph, because the latter is itself a CLOSED submodule
and already contains EVERY actual C² geometric pair. -/
theorem originalSpinOddGeometricC2Span_subset_closedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ
      (originalSpinPhysicalOddGeometricC2Graph c a b hb)) ≤
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph :=
  Submodule.span_le.mpr
    (originalSpinPhysicalOddGeometricC2Graph_subset_closedFourier
      c a b hb)

/-- MAIN J09d3b2 SOURCE-LEVEL GRAPH CORE:
the closure of the complex linear span of actual original
physical quotient geometric deck-odd C² Wirtinger pairs is
the FULL independently built closed physical spin-odd
first-order Fourier graph. No desired closed-graph equality
is passed as an assumption; the reverse inclusion uses
a genuine continuous physical deck projection and the
old complete full Fourier finite graph core. -/
theorem originalSpinOddGeometricC2Span_closure_eq_closedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ
      (originalSpinPhysicalOddGeometricC2Graph c a b hb)).
        topologicalClosure =
      (originalCoverPhysicalOddDolbeaultFourierOperator c a b hb).graph := by
  let E := OriginalCoverPhysicalL2 c a b hb
  let e := originalCoverPhysicalFourierBasis c a b hb
  let sigma := originalCoverPhysicalDolbeaultSymbol c a b
  let P := originalSpinPhysicalOddPairProjectionLinear c a b hb
  let Sfull : Submodule ℂ (E × E) :=
    Submodule.span ℂ
      (Set.range (originalSpinPhysicalFullDolbeaultEigenpair c a b hb))
  let Sodd : Submodule ℂ
      (originalCoverPhysicalOddL2 c a b hb ×
       originalCoverPhysicalOddL2 c a b hb) :=
    Submodule.span ℂ
      (Set.range (originalSpinPhysicalOddDolbeaultEigenpair c a b hb))
  let Sgeom : Submodule ℂ
      (originalCoverPhysicalOddL2 c a b hb ×
       originalCoverPhysicalOddL2 c a b hb) :=
    Submodule.span ℂ (originalSpinPhysicalOddGeometricC2Graph c a b hb)
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal
      (originalSpinOddGeometricC2Span_subset_closedFourier c a b hb)
      (originalCoverPhysicalOddDolbeaultFourierOperator_isClosed c a b hb)
  · intro p hp
    have hFull : ((p.1 : E),(p.2 : E)) ∈
        diagonalGraph e sigma := by
      have hh := hp
      rw [originalCoverPhysicalOddDolbeaultFourierOperator_graph] at hh
      change ((p.1 : E),(p.2 : E)) ∈
        (originalCoverPhysicalDolbeaultFourierOperator c a b hb).graph at hh
      rwa [originalCoverPhysicalDolbeaultFourierOperator_graph] at hh
    have hFullClosure : ((p.1 : E),(p.2 : E)) ∈
        (Sfull.topologicalClosure : Set (E × E)) := by
      change ((p.1 : E),(p.2 : E)) ∈
        ((Submodule.span ℂ
          (Set.range (fun k : FlatTorusFrequency =>
            (e k,sigma k • e k)))).topologicalClosure : Set (E × E))
      rw [diagonalGraph_finite_span_closure]
      exact hFull
    have hProjectionSpan : P '' (Sfull : Set (E × E)) ⊆
        (Sgeom : Set
          (originalCoverPhysicalOddL2 c a b hb ×
           originalCoverPhysicalOddL2 c a b hb)) := by
      rintro q ⟨x,hx,rfl⟩
      have hh : P x ∈ Sodd :=
        originalSpinOddProjection_fullFiniteSpan_subset_oddFiniteSpan
          c a b hb hx
      have hGeom : Sodd ≤ Sgeom :=
        Submodule.span_mono
          (originalSpinOddFiniteModes_subset_geometric c a b hb)
      exact hGeom hh
    have hProjectedClosure :
        P ((p.1 : E),(p.2 : E)) ∈
          closure (P '' (Sfull : Set (E × E))) :=
      (image_closure_subset_closure_image
        (originalSpinPhysicalOddPairProjectionLinear_continuous
          c a b hb)) ⟨_,hFullClosure,rfl⟩
    have hGeomClosure :
        P ((p.1 : E),(p.2 : E)) ∈
          closure (Sgeom : Set
            (originalCoverPhysicalOddL2 c a b hb ×
             originalCoverPhysicalOddL2 c a b hb)) :=
      (closure_mono hProjectionSpan) hProjectedClosure
    rw [originalSpinPhysicalOddPairProjectionLinear_of_odd] at hGeomClosure
    simpa only [Sgeom,Submodule.topologicalClosure_coe] using hGeomClosure

end ArithCoh.Jorgenson.ForwardFlatTorus
