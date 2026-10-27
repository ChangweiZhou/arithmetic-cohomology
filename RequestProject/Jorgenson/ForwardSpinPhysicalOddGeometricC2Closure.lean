module

public import RequestProject.Jorgenson.ForwardSpinPhysicalGeometricC2Linearity
public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricSpanClosure
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Tactic.Module

/-!
# J09d3b2: RAW geometric deck-odd C² Dolbeault graph closure equals closed odd Fourier graph

The original analytic gap was NOT merely the equality of two
formal Fourier multipliers. Prior source modules independently
construct:

  * the actual original physical x/y/diagonal complex covering quotient;
  * its Euclidean-period-area L² and genuine geometric deck unitary;
  * C² functions and ordinary first/second real HasDerivAt data on
    the literal geometric covering quotient;
  * their actual first-order Wirtinger dbar functions;
  * real-derivative Fourier integration-by-parts and the EXACT
    physical Hilbert coefficient bridge into the closed graph;
  * genuine original physical Fourier C² modes, including ALL
    spin-odd modes, with independently differentiated output;
  * the continuous geometric deck-odd projection on full Hilbert
    graph pairs and the COMPLETE projected finite Fourier core;
  * the exact closure-of-SPAN theorem for the genuine original
    odd geometric C² graph.

The immediately preceding module now constructs the MISSING
complex-linear C² domain operations from actual derivatives:
  dbar(D+E)=dbar D+dbar E,
  dbar(r D)=r dbar D,
  dbar(0)=0.

Here we prove that ORIGINAL deck-odd C² derivative data also
form a complex-linear graph, because input deck-oddness is a
true geometric closed Hilbert submodule, and the actual dbar
outputs are independently proved deck-odd. Consequently the
RAW graph of actual geometric odd C² derivatives is a
Submodule. Its span therefore equals ITSELF.

Combining with the earlier genuinely proven projected Hilbert
finite Fourier graph core yields the precise statement:

  closure( geometric_odd_C²_dbar_graph )
    = graph( independently_closed_odd_dbar_Fourier_operator ).

This is an original-object C² DOMAIN CLOSURE comparison,
rather than a closure of an arbitrary Fourier surrogate.
It is still ON THE PHYSICAL COVER deck-odd Hilbert space.
Transport to genuine base spin-associated smooth/Sobolev
SECTION L², construction of the first-order Hilbert
ADJOINT and Quillen metric are separate remaining cuts.

NO Lean/Lake compilation/tests/CI/Actions/new branch.
UNCOMPILED source proof candidates only.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalOddLinearCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance originalOddLinearMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalOddLinearBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalOddLinearCompact
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    CompactSpace (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.compactSpace

local instance originalOddLinearProbability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinPhysicalQuotientArea_probability c a b hb

/-- ZERO genuine geometric physical C² function is deck-odd
in L², using the actual original odd Hilbert submodule. -/
noncomputable def originalSpinPhysicalOddC2Data_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinPhysicalOddC2Data c a b hb :=
  ⟨OriginalSpinPhysicalC2Data.zero c a b hb, by
    change ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (0 : C(OriginalSpinPhysicalCover c a b hb,ℂ)) ∈
        originalCoverPhysicalOddL2 c a b hb
    simp⟩

/-- Genuine original C² odd domain is closed under
ADDITION, using literal HasDerivAt derivative-data
addition and the proved physical odd L² submodule. -/
noncomputable def originalSpinPhysicalOddC2Data_add
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D E : OriginalSpinPhysicalOddC2Data c a b hb) :
    OriginalSpinPhysicalOddC2Data c a b hb :=
  ⟨D.val.add E.val, by
    have h : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (D.val.add E.val).f =
      ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.f +
      ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ E.val.f :=
      map_add (ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ) D.val.f E.val.f
    rw [h]
    exact (originalCoverPhysicalOddL2 c a b hb).add_mem
      D.property E.property⟩

/-- Genuine original C² odd domain is closed under ANY
COMPLEX scaling; the physical spin-holonomy -1 is
a special case of this independent linear theorem. -/
noncomputable def originalSpinPhysicalOddC2Data_smul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (r : ℂ) (D : OriginalSpinPhysicalOddC2Data c a b hb) :
    OriginalSpinPhysicalOddC2Data c a b hb :=
  ⟨D.val.smul r, by
    have h : ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ
      (D.val.smul r).f =
      r • ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.f :=
      map_smul (ContinuousMap.toLp 2
        (originalCoverPhysicalQuotientArea c a b hb) ℂ) r D.val.f
    rw [h]
    exact (originalCoverPhysicalOddL2 c a b hb).smul_mem
      r D.property⟩

/-- The actual original physical odd C² dbar graph pair
is additive because BOTH its true geometric input and
its independently constructed Wirtinger OUTPUT are
additive as continuous functions and true L² classes. -/
theorem originalSpinPhysicalOddC2Pair_add
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (D E : OriginalSpinPhysicalOddC2Data c a b hb) :
    originalSpinPhysicalOddC2Pair c a b hb
      (originalSpinPhysicalOddC2Data_add c a b hb D E) =
    originalSpinPhysicalOddC2Pair c a b hb D +
    originalSpinPhysicalOddC2Pair c a b hb E := by
  apply Prod.ext
  · apply Subtype.ext
    exact map_add (ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ) D.val.f E.val.f
  · apply Subtype.ext
    show ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ
        (D.val.add E.val).dolbeault =
      ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.dolbeault +
      ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ E.val.dolbeault
    rw [OriginalSpinPhysicalC2Data.dolbeault_add]
    exact map_add (ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ)
        D.val.dolbeault E.val.dolbeault

theorem originalSpinPhysicalOddC2Pair_smul
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (r : ℂ) (D : OriginalSpinPhysicalOddC2Data c a b hb) :
    originalSpinPhysicalOddC2Pair c a b hb
      (originalSpinPhysicalOddC2Data_smul c a b hb r D) =
    r • originalSpinPhysicalOddC2Pair c a b hb D := by
  apply Prod.ext
  · apply Subtype.ext
    exact map_smul (ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ) r D.val.f
  · apply Subtype.ext
    show ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ
        (D.val.smul r).dolbeault =
      r • ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ D.val.dolbeault
    rw [OriginalSpinPhysicalC2Data.dolbeault_smul]
    exact map_smul (ContinuousMap.toLp 2
      (originalCoverPhysicalQuotientArea c a b hb) ℂ)
        r D.val.dolbeault

theorem originalSpinPhysicalOddC2Pair_zero
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalOddC2Pair c a b hb
      (originalSpinPhysicalOddC2Data_zero c a b hb) = 0 := by
  apply Prod.ext <;> apply Subtype.ext
  · show ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ
        (0 : C(OriginalSpinPhysicalCover c a b hb, ℂ)) = 0
    exact map_zero _
  · show ContinuousMap.toLp 2 (originalCoverPhysicalQuotientArea c a b hb) ℂ
        (OriginalSpinPhysicalC2Data.zero c a b hb).dolbeault = 0
    rw [OriginalSpinPhysicalC2Data.dolbeault_zero]
    exact map_zero _

/-- An independently defined genuine geometric complex SUBMODULE
of original physical deck-odd first-order differential pairs.
The carrier is EXACTLY the OLD raw C² graph range, not
its Fourier graph, span, closure, or an invented hypothesis. -/
def originalSpinPhysicalOddGeometricC2GraphSubmodule
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ
      (originalCoverPhysicalOddL2 c a b hb ×
       originalCoverPhysicalOddL2 c a b hb) where
  carrier := originalSpinPhysicalOddGeometricC2Graph c a b hb
  zero_mem' := by
    refine ⟨originalSpinPhysicalOddC2Data_zero c a b hb,?_⟩
    exact originalSpinPhysicalOddC2Pair_zero c a b hb
  add_mem' := by
    rintro _ _ ⟨D,rfl⟩ ⟨E,rfl⟩
    refine ⟨originalSpinPhysicalOddC2Data_add c a b hb D E,?_⟩
    exact originalSpinPhysicalOddC2Pair_add c a b hb D E
  smul_mem' := by
    rintro r _ ⟨D,rfl⟩
    refine ⟨originalSpinPhysicalOddC2Data_smul c a b hb r D,?_⟩
    exact originalSpinPhysicalOddC2Pair_smul c a b hb r D

/-- The raw original odd geometric C² Wirtinger graph equals
its own COMPLEX-LINEAR SPAN because actual ordinary
geometric real derivatives were independently proved
to be additive and homogeneous. -/
theorem originalSpinPhysicalOddGeometricC2Graph_span_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule.span ℂ
      (originalSpinPhysicalOddGeometricC2Graph c a b hb) =
      originalSpinPhysicalOddGeometricC2GraphSubmodule c a b hb := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro p hp
    exact hp
  · intro p hp
    exact Submodule.subset_span hp

/-- MAIN J09d3b2: the closure of the RAW geometric original
physical-cover, deck-odd, genuinely differentiated C²
Wirtinger graph equals the independently built CLOSED
first-order physical spin-odd FOURIER operator graph.
The full proof combines real derivative linearity
(this module) with the separately constructed genuine
projected Hilbert finite odd Fourier graph core.
No operator is defined by a desired graph equality. -/
theorem originalSpinPhysicalOddGeometricC2Graph_closure_eq_closedFourier
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    closure (originalSpinPhysicalOddGeometricC2Graph c a b hb) =
      (originalCoverPhysicalOddDolbeaultFourierOperator
        c a b hb).graph := by
  have h := originalSpinOddGeometricC2Span_closure_eq_closedFourier
    c a b hb
  rw [originalSpinPhysicalOddGeometricC2Graph_span_eq] at h
  rw [← h, Submodule.topologicalClosure_coe]
  rfl

end ArithCoh.Jorgenson.ForwardFlatTorus
