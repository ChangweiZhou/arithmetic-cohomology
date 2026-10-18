module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelTwoSheetL2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp

/-!
# J09d3b3a: ACTUAL measurable sign-associated spin L2 Hilbert section carrier

The previous source constructs an explicit BOREL equivalence

    Phi : B×Bool ≃ᵐ X_phys

between the ORIGINAL elliptic complex base with its two physical
sheets and the independently constructed physical complex quotient.
It equips B×Bool with the geometric pushback of genuine normalized
Euclidean covering area and constructs a REAL Hilbert L² unitary.

Now the ORIGINAL associated sign-line relation

  (x,v) ~ (Deck(x),-v)

becomes precisely the pointwise relation for functions
on B×Bool:

  f(y,!sheet) = -f(y,sheet).

To make this an ACTUAL HILBERT SECTION SPACE, not merely a pointwise
choice of representatives, we construct:
  * the Borel sheet flip F(y,flag)=(y,!flag);
  * its genuine MEASURE PRESERVATION for the geometrically derived
    two-sheet measure, by conjugating the independently proved
    physical Euclidean-area-preserving deck involution through Phi;
  * a complex LINEAR ISOMETRIC involution on the real Lp 2 Hilbert
    space on B×Bool via Mathlib's measureEquivL2;
  * the CLOSED complex submodule of genuine a.e. anti-invariant
    L² classes satisfying F_L2(f)=-f, which is therefore a Hilbert
    section-space carrier for the ACTUAL sign cocycle.

The construction never evaluates a noncanonical function value of an
L² class at a sheet. It is intrinsically a subspace of measurable
equivalence classes modulo the genuine original Euclidean measure.

We also prove that the true Borel pair measure projects under
fst:B×Bool→B to the independently normalized ORIGINAL base
Euclidean quotient measure. The base fibre-norm normalization is
therefore geometrically fixed, not an eta/Quillen target.

The next mathematical cut is to show that the genuine Borel
two-sheet Hilbert unitary carries THIS odd Hilbert submodule to the
independently constructed physical-cover deck-odd Hilbert submodule.
The old equivalence of pointwise Borel odd functions/associated
sections and the Borel area splitting will then identify the
Hilbert carrier with actual measurable base sign-line sections.

No Lean/Lake tests, builds, CI/GitHub Actions, or new branch.
UNCOMPILED source candidates only.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalPairFlipCoverMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalPairFlipBaseMeasurable
    (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinGeometricBase a b hb) := borel _

/-- Literal exchange of the TWO genuine original complex-cover
sheets, over the SAME original elliptic base point. -/
def originalSpinBorelBoolFlip
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    OriginalSpinGeometricBase a b hb × Bool :=
  (p.1,!p.2)

/-- The actual Bool flip is a BOREL equivalence whose inverse
is ITSELF, not an abstract Hilbert-space sign substitution. -/
def originalSpinBorelBoolFlipEquiv
    (a b : ℝ) (hb : 0 < b) :
    (OriginalSpinGeometricBase a b hb × Bool) ≃ᵐ
      (OriginalSpinGeometricBase a b hb × Bool) where
  toEquiv :=
    { toFun := originalSpinBorelBoolFlip
      invFun := originalSpinBorelBoolFlip
      left_inv := by
        rintro ⟨y,sheet⟩
        cases sheet <;> rfl
      right_inv := by
        rintro ⟨y,sheet⟩
        cases sheet <;> rfl }
  measurable_toFun := by
    change Measurable (fun p :
        OriginalSpinGeometricBase a b hb × Bool => (p.1,!p.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun p :
        OriginalSpinGeometricBase a b hb × Bool => (p.1,!p.2))
    fun_prop

/-- The genuine Borel geometric two-sheet map CONJUGATES
the Bool sheet flip with the independently built ORIGINAL
physical complex-period DECK homeomorphism, pointwise. -/
theorem originalSpinBorelBoolFlip_conjugates_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinGeometricBase a b hb × Bool) :
    originalSpinBorelTwoSheetEquiv c a b hb
      (originalSpinBorelBoolFlip p) =
    originalCoverPhysicalDeckHomeomorph c a b hb
      (originalSpinBorelTwoSheetEquiv c a b hb p) :=
  originalSpinBorelTwoSheet_deck_flip c a b hb p

/-- IMPORTANT: the actual Bool sheet-flip preserves the
REAL original Euclidean two-sheet measure. It is obtained
by conjugating the true physical-cover deck AREA-preserving
homeomorphism, not by assuming fair Bool counting measure. -/
theorem originalSpinBorelBoolFlip_measurePreserving
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurePreserving (originalSpinBorelBoolFlipEquiv a b hb)
      (originalSpinBorelTwoSheetMeasure c a b hb)
      (originalSpinBorelTwoSheetMeasure c a b hb) := by
  let E := originalSpinBorelTwoSheetEquiv c a b hb
  let D := originalCoverPhysicalDeckHomeomorph c a b hb
  have hE := originalSpinBorelTwoSheet_measurePreserving c a b hb
  have hD := originalSpinPhysicalDeck_measurePreserving c a b hb
  have hInv := MeasurePreserving.symm E hE
  have heq :
      (fun p => E.symm (D (E p))) =
        (originalSpinBorelBoolFlipEquiv a b hb :
          OriginalSpinGeometricBase a b hb × Bool →
          OriginalSpinGeometricBase a b hb × Bool) := by
    funext p
    apply E.injective
    rw [E.apply_symm_apply]
    exact (originalSpinBorelBoolFlip_conjugates_deck c a b hb p).symm
  change MeasurePreserving
    (fun p => E.symm (D (E p)))
    (originalSpinBorelTwoSheetMeasure c a b hb)
    (originalSpinBorelTwoSheetMeasure c a b hb)
  exact hInv.comp (hD.comp hE)

/-- ACTUAL HILBERT L² sheet-flip unitary, from geometric
measurable-equivalence and true original physical area. -/
noncomputable def originalSpinBorelBoolFlipL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb) :=
  measureEquivL2 (originalSpinBorelBoolFlipEquiv a b hb)
    (originalSpinBorelBoolFlip_measurePreserving c a b hb)

/-- The original physical sign line's MEASURABLE SECTION L²
space, modelled by a.e. anti-invariant Borel two-sheet
functions with the actual pulled-back Euclidean-area measure.
It is defined as a genuine COMPLEX SUBMODULE of Lp—not
as the desired Quillen determinant or Fourier eigenspace. -/
def originalSpinAssociatedBorelSectionL2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ
      (Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb)) where
  carrier := {f | originalSpinBorelBoolFlipL2Equiv c a b hb f = -f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change originalSpinBorelBoolFlipL2Equiv c a b hb (f+g) = -(f+g)
    rw [map_add,hf,hg]
    module
  smul_mem' := by
    intro r f hf
    change originalSpinBorelBoolFlipL2Equiv c a b hb (r • f)=-(r • f)
    rw [map_smul,hf]
    module

/-- The original measurable sign-line section L² submodule
is CLOSED, because the genuine Borel sheet flip is an
area-preserving HILBERT unitary and complex negation
is continuous. Thus it is a closed Hilbert subspace
and automatically contains its L² Cauchy completions. -/
theorem originalSpinAssociatedBorelSectionL2_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalSpinAssociatedBorelSectionL2 c a b hb :
      Set (Lp ℂ 2 (originalSpinBorelTwoSheetMeasure c a b hb))) := by
  change IsClosed {f : Lp ℂ 2
    (originalSpinBorelTwoSheetMeasure c a b hb) |
      originalSpinBorelBoolFlipL2Equiv c a b hb f = -f}
  exact isClosed_eq
    (originalSpinBorelBoolFlipL2Equiv c a b hb).continuous
    continuous_neg

/-- Original BOREL paired covering Euclidean-area measure
projects to precisely the independently constructed
normalized original elliptic BASE Euclidean area.
The proof is equality of map measures via the true
physical-cover quotient and base/cover measure
pushforward, not an assumed product probability law. -/
theorem originalSpinBorelTwoSheetMeasure_base_marginal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map Prod.fst
      (originalSpinBorelTwoSheetMeasure c a b hb) =
      flatComplexQuotientArea a b hb.ne' := by
  let E := originalSpinBorelTwoSheetEquiv c a b hb
  let P := originalCoverPhysicalToBaseHom c a b hb
  have hPoint :
      (fun x : OriginalSpinPhysicalCover c a b hb =>
        (E.symm x).1) = P := by
    funext x
    have h := originalSpinBorelTwoSheetMap_over
      c a b hb (E.symm x)
    rw [E.apply_symm_apply] at h
    exact h.symm
  calc
    Measure.map Prod.fst (originalSpinBorelTwoSheetMeasure c a b hb) =
      Measure.map (fun x => (E.symm x).1)
        (originalCoverPhysicalQuotientArea c a b hb) := by
          unfold originalSpinBorelTwoSheetMeasure
          rw [Measure.map_map measurable_fst E.symm.measurable]
    _ = Measure.map P (originalCoverPhysicalQuotientArea c a b hb) := by
          rw [hPoint]
    _ = flatComplexQuotientArea a b hb.ne' :=
      (originalCoverPhysicalToBase_measurePreserving c a b hb).map_eq

end ArithCoh.Jorgenson.ForwardFlatTorus
