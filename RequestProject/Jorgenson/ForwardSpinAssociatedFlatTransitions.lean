module

public import RequestProject.Jorgenson.ForwardSpinAssociatedLocalFrames
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Piecewise
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Tactic.FunProp

/-!
# Genuine ORIGINAL elliptic sign-line transition functions: LOCALLY CONSTANT ±1

The preceding source constructs for every original base point
a continuous associated-line local frame from the literal
x/y/diagonal physical double cover and its Bool-labelled
evenly covered chart. The sign-line total space is the actual
quotient of the physical covering product by
    (x,v)~(x+deck,-v).

Two local first-sheet lifts of the SAME base point must be
identical or differ by the unique TRUE deck translation.
Both local lifts are continuous in the original physical
complex quotient. Therefore the coincidence set is CLOSED,
and the deck-difference set is CLOSED; these complementary
sets partition each actual chart overlap, so both are OPEN.

Consequently the geometric associated sign-line frame
transition
   sigma_yy'(z) = +1 if the physical sheet lifts agree,
                  -1 if they differ by deck
is a CONTINUOUS (hence locally constant) complex function,
with values ±1. The overlap equality of the original
geometric local frames is
   [sheet_y(z),v] = [sheet_y'(z), sigma_yy'(z) * v].
All arguments derive from the original physical quotient,
actual two-point fibre, and true sign-associated equivalence;
no synthetic gluing cocycle is inserted.

The locally constant transition functions supply flat
topological C-line atlas data and ensure any would-be
holomorphic transition is holomorphic. Packaging the local
fibrewise bijections as FULL homeomorphisms of preimages
and Mathlib VectorBundle/holomorphic section structures
remains a separate, explicitly logged step.

No Lean compilation/Lake/CI. UNCOMPILED proof source only.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The ACTUAL overlap of the two original complex-period
base neighborhoods produced by the Bool covering atlas. -/
def originalSpinFrameOverlap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    Set (OriginalSpinGeometricBase a b hb) :=
  originalSpinCoverFrameBase c a b hb y ∩
    originalSpinCoverFrameBase c a b hb y'

theorem originalSpinFrameOverlap_open
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    IsOpen (originalSpinFrameOverlap c a b hb y y') :=
  (originalSpinCoverFrameBase_open c a b hb y).inter
    (originalSpinCoverFrameBase_open c a b hb y')

/-- The first genuine physical covering lift over the FIRST
chart, restricted to its actual base overlap. -/
noncomputable def originalSpinFrameOverlapFirst
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    C({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'},
      OriginalSpinPhysicalCover c a b hb) :=
  {
    toFun := fun z => originalSpinPhysicalLocalSheet c a b hb y false
      ⟨z.val,z.property.1⟩
    continuous_toFun := by
      have hinc : Continuous
          (fun z : {z : OriginalSpinGeometricBase a b hb //
            z ∈ originalSpinFrameOverlap c a b hb y y'} =>
              (⟨z.val,z.property.1⟩ :
                {z : OriginalSpinGeometricBase a b hb //
                  z ∈ originalSpinCoverFrameBase c a b hb y})) := by
        fun_prop
      exact (originalSpinPhysicalLocalSheet c a b hb y false).continuous.comp hinc
  }

/-- The corresponding continuous first covering lift from
the SECOND original base chart, on their common overlap. -/
noncomputable def originalSpinFrameOverlapSecond
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    C({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'},
      OriginalSpinPhysicalCover c a b hb) :=
  {
    toFun := fun z => originalSpinPhysicalLocalSheet c a b hb y' false
      ⟨z.val,z.property.2⟩
    continuous_toFun := by
      have hinc : Continuous
          (fun z : {z : OriginalSpinGeometricBase a b hb //
            z ∈ originalSpinFrameOverlap c a b hb y y'} =>
              (⟨z.val,z.property.2⟩ :
                {z : OriginalSpinGeometricBase a b hb //
                  z ∈ originalSpinCoverFrameBase c a b hb y'})) := by
        fun_prop
      exact (originalSpinPhysicalLocalSheet c a b hb y' false).continuous.comp hinc
  }

/-- The original covering exact-two-sheet theorem gives an
EXHAUSTIVE split of every chart-overlap base point: the two
chosen continuous physical sheet lifts agree or differ
by the unique nonidentity physical deck shift. -/
theorem originalSpinFrameOverlap_same_or_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'}) :
    originalSpinFrameOverlapFirst c a b hb y y' z =
      originalSpinFrameOverlapSecond c a b hb y y' z ∨
    originalSpinFrameOverlapFirst c a b hb y y' z =
      originalSpinFrameOverlapSecond c a b hb y y' z +
        originalCoverPhysicalDeckPoint c a b hb :=
  originalSpinPhysicalLocalFrame_overlap_character c a b hb
    y y' z.val z.property.1 z.property.2

/-- The SAME-SHEET locus is closed, since both physical covering
local lifts are actual continuous functions to a Hausdorff
complex-period quotient. -/
def originalSpinFrameOverlapSameSet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    Set {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'} :=
  {z | originalSpinFrameOverlapFirst c a b hb y y' z =
       originalSpinFrameOverlapSecond c a b hb y y' z}

theorem originalSpinFrameOverlapSameSet_closed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    IsClosed (originalSpinFrameOverlapSameSet c a b hb y y') := by
  letI : T2Space (OriginalSpinPhysicalCover c a b hb) :=
    (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.t2Space
  exact isClosed_eq
    (originalSpinFrameOverlapFirst c a b hb y y').continuous
    (originalSpinFrameOverlapSecond c a b hb y y').continuous

/-- The DISTINCT-SHEET locus is also closed, because the old
actual deck displacement is a continuous translation of the
second lift, in the original physical complex quotient. -/
def originalSpinFrameOverlapDeckSet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    Set {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'} :=
  {z | originalSpinFrameOverlapFirst c a b hb y y' z =
       originalSpinFrameOverlapSecond c a b hb y y' z +
         originalCoverPhysicalDeckPoint c a b hb}

theorem originalSpinFrameOverlapDeckSet_closed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    IsClosed (originalSpinFrameOverlapDeckSet c a b hb y y') := by
  letI : T2Space (OriginalSpinPhysicalCover c a b hb) :=
    (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.t2Space
  exact isClosed_eq
    (originalSpinFrameOverlapFirst c a b hb y y').continuous
    ((originalSpinFrameOverlapSecond c a b hb y y').continuous.add
      continuous_const)

/-- These two loci are EXACT COMPLEMENTS: a given physical
covering point cannot equal its nontrivial deck translate. -/
theorem originalSpinFrameOverlap_same_compl_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    originalSpinFrameOverlapSameSet c a b hb y y' =
      (originalSpinFrameOverlapDeckSet c a b hb y y')ᶜ := by
  ext z
  constructor
  · intro hsame hdeck
    have hz : originalSpinFrameOverlapSecond c a b hb y y' z +
      originalCoverPhysicalDeckPoint c a b hb =
        originalSpinFrameOverlapSecond c a b hb y y' z :=
      hdeck.symm.trans hsame
    exact (originalSpinPhysicalSheet_deck_ne
      c a b hb (originalSpinFrameOverlapSecond c a b hb y y' z)) hz
  · intro hnot
    rcases originalSpinFrameOverlap_same_or_deck c a b hb y y' z with h | h
    · exact h
    · exact (hnot h).elim

/-- The ORIGINAL same-sheet locus is both OPEN and CLOSED,
because it is the complement of the separately proved closed
deck-difference locus. -/
theorem originalSpinFrameOverlapSameSet_clopen
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    IsClopen (originalSpinFrameOverlapSameSet c a b hb y y') :=
  ⟨originalSpinFrameOverlapSameSet_closed c a b hb y y',
    by
      rw [originalSpinFrameOverlap_same_compl_deck]
      exact (originalSpinFrameOverlapDeckSet_closed c a b hb y y').isOpen_compl⟩

open Classical in
/-- The geometric sign change on the actual overlap,
obtained by comparing the ORIGINAL physical continuous
covering sheets, never by prescribing theta or eta data. -/
noncomputable def originalSpinFrameOverlapSign
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb) :
    C({z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'},ℂ) :=
  {
    toFun := fun z =>
      if z ∈ originalSpinFrameOverlapSameSet c a b hb y y'
        then 1 else -1
    continuous_toFun := by
      classical
      have hcl := originalSpinFrameOverlapSameSet_clopen c a b hb y y'
      apply continuous_if
      · intro z hz
        rw [Set.setOf_mem_eq, hcl.frontier_eq] at hz
        exact (Set.notMem_empty _ hz).elim
      · exact continuous_const.continuousOn
      · exact continuous_const.continuousOn
  }

theorem originalSpinFrameOverlapSign_eq_one_or_neg_one
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'}) :
    originalSpinFrameOverlapSign c a b hb y y' z = (1:ℂ) ∨
    originalSpinFrameOverlapSign c a b hb y y' z = -(1:ℂ) := by
  classical
  by_cases hz : z ∈ originalSpinFrameOverlapSameSet c a b hb y y'
  · left
    simp [originalSpinFrameOverlapSign,hz]
  · right
    simp [originalSpinFrameOverlapSign,hz]

/-- MAIN FLAT TRANSITION ENDPOINT: the two ACTUAL sign-line local
frames differ by multiplication by the independently constructed
CONTINUOUS ±1 transition function on their true base overlap.
It is constant near each point, as the two sign loci are clopen. -/
theorem originalSpinAssociatedLocalFrame_transition
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y y' : OriginalSpinGeometricBase a b hb)
    (z : {z : OriginalSpinGeometricBase a b hb //
      z ∈ originalSpinFrameOverlap c a b hb y y'})
    (v : ℂ) :
    originalSpinAssociatedLocalFrame c a b hb y
        (⟨z.val,z.property.1⟩,v) =
    originalSpinAssociatedLocalFrame c a b hb y'
        (⟨z.val,z.property.2⟩,
          originalSpinFrameOverlapSign c a b hb y y' z*v) := by
  classical
  by_cases hsame :
      z ∈ originalSpinFrameOverlapSameSet c a b hb y y'
  · have h := hsame
    change originalSpinFrameOverlapFirst c a b hb y y' z =
      originalSpinFrameOverlapSecond c a b hb y y' z at h
    have hsign : originalSpinFrameOverlapSign c a b hb y y' z = 1 := by
      simp [originalSpinFrameOverlapSign,hsame]
    change originalSpinAssociatedClass c a b hb
      (originalSpinFrameOverlapFirst c a b hb y y' z) v =
      originalSpinAssociatedClass c a b hb
      (originalSpinFrameOverlapSecond c a b hb y y' z)
      (originalSpinFrameOverlapSign c a b hb y y' z*v)
    rw [h, hsign, one_mul]
  · have hdeck : originalSpinFrameOverlapFirst c a b hb y y' z =
        originalSpinFrameOverlapSecond c a b hb y y' z +
          originalCoverPhysicalDeckPoint c a b hb := by
      rcases originalSpinFrameOverlap_same_or_deck c a b hb y y' z with h | h
      · exact False.elim (hsame h)
      · exact h
    change originalSpinAssociatedClass c a b hb
      (originalSpinFrameOverlapFirst c a b hb y y' z) v =
      originalSpinAssociatedClass c a b hb
      (originalSpinFrameOverlapSecond c a b hb y y' z)
      (originalSpinFrameOverlapSign c a b hb y y' z*v)
    rw [hdeck]
    have hsign : originalSpinFrameOverlapSign c a b hb y y' z = -1 := by
      simp [originalSpinFrameOverlapSign,hsame]
    rw [hsign]
    simpa only [neg_one_mul,neg_neg] using
      (originalSpinAssociatedClass_deck c a b hb
        (originalSpinFrameOverlapSecond c a b hb y y' z) (-v))

end ArithCoh.Jorgenson.ForwardFlatTorus
