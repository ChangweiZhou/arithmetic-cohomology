module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalCoveringAtlas
public import RequestProject.Jorgenson.ForwardSpinAssociatedSections
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.FiberBundle.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.SimpRw

/-!
# ORIGINAL 2-sheeted elliptic physical covering: local charts with EXACT Bool fibre

The previous original-object producer derives IsCoveringMap for the
physical complex-period x/y/diagonal quotient P_c : X_c -> X_base.
The old independent fibre computation proves every fibre has exactly
two points, namely x and x+delta_c, where delta_c is the TRUE
nonidentity physical deck translation (1, tau, 1 respectively).This source replaces an unspecified fibre type in the generic
IsCoveringMap chart with an explicitly constructed finite fibre
Bool = {first sheet, deck-translated sheet}:

   P_c^(-1){y} ≃ Bool,

where the equivalence sends an actual covering point to its correct
one of the two physical sheets. The forward direction depends on
the genuine exact original two-sheet theorem, and the inverse is
constructed from the old actual physical base lift plus deck point.

Since covering fibres are DISCRETE, the equivalence upgrades to a
HOMEOMORPHISM. Composing Mathlib's ACTUAL evenly-covered local
trivialization with this two-sheet homeomorphism yields a real

  Bundle.Trivialization Bool P_c

about EVERY original base point. This is an explicit topological
double-cover atlas of the ORIGINAL complex-period covering, not
a hypothesis choosing local sheets or prescribing a spin section.

The associated complex sign-line local charts are a further
consumer. No Lean/Lake/CI; UNCOMPILED SOURCE CANDIDATE.
-/

@[expose] public noncomputable section

open Set Topology Bundle

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual first physical sheet above a base point,
using the OLD SURJECTIVITY proof for the original complex
quotient map, with no continuous global lifting assertion. -/
noncomputable def originalSpinFirstPhysicalSheet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    OriginalSpinPhysicalCover c a b hb :=
  originalSpinChoosePhysicalLift c a b hb y

theorem originalSpinFirstPhysicalSheet_over
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalSpinFirstPhysicalSheet c a b hb y) = y :=
  originalSpinChoosePhysicalLift_over c a b hb y

/-- The two TRUE sheet points are distinct at EVERY original
base point. Otherwise the nonzero physical deck period would
equal zero in the original covering quotient. -/
theorem originalSpinPhysicalSheet_deck_ne
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    x+originalCoverPhysicalDeckPoint c a b hb ≠ x := by
  intro h
  have hd : originalCoverPhysicalDeckPoint c a b hb = 0 := by
    apply add_left_cancel (a := x)
    simpa only [add_zero] using h
  exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd

/-- The chosen first and second physical sheets over y have
the true original covering period coordinates and map to the
SAME ORIGINAL BASE point y. -/
noncomputable def originalSpinPhysicalSheetPoint
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Bool → (originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}
  | false =>
      ⟨originalSpinFirstPhysicalSheet c a b hb y, by
        simpa using originalSpinFirstPhysicalSheet_over c a b hb y⟩
  | true =>
      ⟨originalSpinFirstPhysicalSheet c a b hb y +
        originalCoverPhysicalDeckPoint c a b hb, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          rw [originalCoverPhysicalToBase_deck_invariant]
          exact originalSpinFirstPhysicalSheet_over c a b hb y⟩

open scoped Classical in
/-- An actual original covering fibre, not an abstract two
element set, is equivalent to Bool by its own proved physical
deck involution and exhaustive two-sheet classification. -/
noncomputable def originalSpinPhysicalFibreEquivBool
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) ≃ Bool where
  toFun z :=
    if z.val = originalSpinFirstPhysicalSheet c a b hb y
      then false else true
  invFun := originalSpinPhysicalSheetPoint c a b hb y
  left_inv z := by
    have hz : originalCoverPhysicalToBaseHom c a b hb z.val =
      originalCoverPhysicalToBaseHom c a b hb
        (originalSpinFirstPhysicalSheet c a b hb y) := by
      simpa only [originalSpinFirstPhysicalSheet_over c a b hb y] using z.property
    obtain heq | hdeck :=
      (originalCoverPhysicalToBaseHom_fibre_exact c a b hb
        z.val (originalSpinFirstPhysicalSheet c a b hb y)).mp hz
    · apply Subtype.ext
      simpa [originalSpinPhysicalSheetPoint,heq]
    · apply Subtype.ext
      have hn :=
        originalSpinPhysicalSheet_deck_ne c a b hb
          (originalSpinFirstPhysicalSheet c a b hb y)
      simpa [originalSpinPhysicalSheetPoint,hdeck,hn]
  right_inv sheet := by
    cases sheet
    · simp [originalSpinPhysicalSheetPoint]
    · have hn :=
        originalSpinPhysicalSheet_deck_ne c a b hb
          (originalSpinFirstPhysicalSheet c a b hb y)
      simp [originalSpinPhysicalSheetPoint,hn]

/-- The actual fibre inherits a DISCRETE topology from the
independently established IsCoveringMap, so its two-sheet
equivalence is a genuine topological HOMEOMORPHISM. -/
noncomputable def originalSpinPhysicalFibreHomeomorphBool
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) ≃ₜ Bool := by
  letI : DiscreteTopology
      ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) :=
    (originalCoverPhysicalToBase_evenlyCovered c a b hb y).discreteTopology_fiber
  exact
    { originalSpinPhysicalFibreEquivBool c a b hb y with
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- A true ORIGINAL two-sheeted local covering chart with
the EXPLICIT topological fibre Bool. Its construction consumes
the IsCoveringMap producer, not an abstract atlas axiom. -/
noncomputable def originalSpinPhysicalTwoSheetTrivialization
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    Trivialization Bool (originalCoverPhysicalToBaseHom c a b hb) := by
  letI : Nonempty
      ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) :=
    ⟨originalSpinPhysicalSheetPoint c a b hb y false⟩
  exact ((originalCoverPhysicalToBase_evenlyCovered c a b hb y).toTrivialization).transFiberHomeomorph
      (originalSpinPhysicalFibreHomeomorphBool c a b hb y)

/-- Every original base point lies in the OPEN base set of the
actual explicitly two-sheeted Bool local trivialization. -/
theorem originalSpinPhysicalTwoSheetTrivialization_mem_base
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (y : OriginalSpinGeometricBase a b hb) :
    y ∈ (originalSpinPhysicalTwoSheetTrivialization c a b hb y).baseSet := by
  letI : Nonempty
      ((originalCoverPhysicalToBaseHom c a b hb) ⁻¹' {y}) :=
    ⟨originalSpinPhysicalSheetPoint c a b hb y false⟩
  exact (originalCoverPhysicalToBase_evenlyCovered c a b hb y).mem_toTrivialization_baseSet

end ArithCoh.Jorgenson.ForwardFlatTorus
