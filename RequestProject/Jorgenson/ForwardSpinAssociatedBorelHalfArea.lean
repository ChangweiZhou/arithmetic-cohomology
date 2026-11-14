module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSections
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import RequestProject.Jorgenson.ForwardSpinCoverDeckGeometricL2
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# J09d3b3a: EXACT half-sheet area disintegration for the ORIGINAL Borel cover gauge

A dangerous misconception for this two-sheeted (FINITELY sheeted)
covering is that the chosen measurable sheet has measure zero.
It does NOT: each of the two Borel sheets carries exactly HALF of
the total normalized Euclidean physical covering area.

We prove this fact, rather than postulate a normalization:

* The Borel gauge sigma:B->X is a pointwise right inverse of the
  ORIGINAL complex cover pi:X->B. Its selected sheet is
       S={x∈X | x=sigma(pi(x))}.
* The actual physical deck homeomorphism D:X->X, constructed
  independently from physical complex-period translations,
  preserves the independently constructed Euclidean area μX.
* D exchanges S and its complement, keeps pi fixed and has
  order two, all from the genuine two-sheet fibre theorem.
* For ANY Borel base set A the two pieces
       S∩pi^-1(A),  Sᶜ∩pi^-1(A)
  have EQUAL physical measure, and partition pi^-1(A).
* Since the original covering map pi pushes normalized μX
  to normalized μB, the exact formula is

    2 * μX(S∩pi^-1(A)) = μB(A).

* As a result the actual Borel gauge selector sigma has pushforward

    sigma_* μB = 2 * (μX restricted to S).

This is the key measurable finite-to-one DISINTEGRATION theorem
required to evaluate arbitrary original-cover L2 equivalence
classes along sigma. Unlike a heuristic pointwise formula, this
measure identity proves the selector is nonsingular, so that
changing a physical L2 representative on a μX-null set also
changes its gauge restriction only on a μB-null set.

The source does NOT identify full spin-line L2 with physical odd
L2 merely by naming them equivalent. Its construction on
AEEqFun/Lp equivalence classes and the Hilbert adjoint remain
separate actual mathematical tasks.

No Lean/Lake compilation, tests, CI, GitHub Actions or new branch.
Uncompiled Lean proof source candidates only.
-/

@[expose] public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalHalfAreaCoverMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalHalfAreaCoverBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalHalfAreaBaseMeasurable
    (a b : ℝ) (hb : b ≠ 0) :
    MeasurableSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := borel _

local instance originalHalfAreaBaseBorel
    (a b : ℝ) (hb : b ≠ 0) :
    BorelSpace (ℂ ⧸ flatComplexPeriodLattice a b hb) := ⟨rfl⟩

local instance originalHalfAreaCoverSecondCountable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    SecondCountableTopology (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).isEmbedding.secondCountableTopology

local instance originalHalfAreaCoverT2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    T2Space (OriginalSpinPhysicalCover c a b hb) :=
  (originalCoverPhysicalQuotientHomeomorph c a b hb).symm.t2Space

/-- The REAL BOREL fundamental sheet chosen by the explicit
measurable x/y/diagonal covering right inverse. -/
def originalSpinBorelFirstSheet
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Set (OriginalSpinPhysicalCover c a b hb) :=
  {x | x = originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb x)}

theorem originalSpinBorelFirstSheet_measurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSet (originalSpinBorelFirstSheet c a b hb) :=
  measurableSet_eq_fun measurable_id
    ((originalSpinBorelPhysicalLift_measurable c a b hb).comp
      (originalCoverPhysicalToBaseHom_continuous c a b hb).measurable)

/-- The independently built original PHYSICAL deck
homeomorphism equals its original literal nontrivial
spatial-cover period translation at EVERY quotient point. -/
theorem originalSpinPhysicalDeckHomeomorph_eq_add
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalCoverPhysicalDeckHomeomorph c a b hb x =
      x + originalCoverPhysicalDeckPoint c a b hb := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [originalCoverPhysicalDeckHomeomorph_mk]
  change (QuotientAddGroup.mk
      (z+originalCoverPhysicalDeckDisplacement c a b) :
        OriginalSpinPhysicalCover c a b hb) =
      QuotientAddGroup.mk z +
        QuotientAddGroup.mk (originalCoverPhysicalDeckDisplacement c a b)
  rfl

/-- The actual original physical deck translation is
AREA PRESERVING for the independently constructed normalized
Euclidean physical period-cell area. -/
theorem originalSpinPhysicalDeck_measurePreserving
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurePreserving
      (originalCoverPhysicalDeckHomeomorph c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb)
      (originalCoverPhysicalQuotientArea c a b hb) := by
  let E := (originalCoverPhysicalQuotientHomeomorph c a b hb).toMeasurableEquiv
  let hE := originalCoverPhysicalQuotient_measurePreserving c a b hb
  let hD := originalCoverDeckTorus_measurePreserving c
  change MeasurePreserving
    (fun x => E.symm
      (originalCoverDeckHalfTurn c + E x))
    (originalCoverPhysicalQuotientArea c a b hb)
    (originalCoverPhysicalQuotientArea c a b hb)
  exact (MeasurePreserving.symm E hE).comp (hD.comp hE)

/-- The original geometric Borel sheet and its deck-translated
sheet are EXACT COMPLEMENTS; there is no third sheet. -/
theorem originalSpinBorelFirstSheet_deck_compl
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalCoverPhysicalDeckHomeomorph c a b hb x ∈
      originalSpinBorelFirstSheet c a b hb ↔
    x ∉ originalSpinBorelFirstSheet c a b hb := by
  rw [originalSpinPhysicalDeckHomeomorph_eq_add]
  have hsign := originalSpinBorelDeckSign_deck_odd c a b hb x
  have hbase :=
    originalCoverPhysicalToBase_deck_invariant c a b hb x
  by_cases hx : x ∈ originalSpinBorelFirstSheet c a b hb
  · have hne :
      x+originalCoverPhysicalDeckPoint c a b hb ∉
        originalSpinBorelFirstSheet c a b hb := by
      intro h
      have heq := hx
      change x = originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb x) at heq
      change x+originalCoverPhysicalDeckPoint c a b hb =
        originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb
            (x+originalCoverPhysicalDeckPoint c a b hb)) at h
      rw [hbase] at h
      rw [← heq] at h
      have hd : originalCoverPhysicalDeckPoint c a b hb = 0 := by
        apply add_left_cancel (a := x)
        simpa only [add_zero] using h
      exact originalCoverPhysicalDeckPoint_ne_zero c a b hb hd
    exact iff_of_false hne (by simpa using hx)
  · have hother : x =
        originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb x) +
            originalCoverPhysicalDeckPoint c a b hb := by
      have hf := (originalCoverPhysicalToBaseHom_fibre_exact
        c a b hb x
        (originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb x))).mp
          (by rw [originalSpinBorelPhysicalLift_over])
      exact hf.resolve_left hx
    have hmem :
        x+originalCoverPhysicalDeckPoint c a b hb ∈
          originalSpinBorelFirstSheet c a b hb := by
      change x+originalCoverPhysicalDeckPoint c a b hb =
        originalSpinBorelPhysicalLift c a b hb
          (originalCoverPhysicalToBaseHom c a b hb
            (x+originalCoverPhysicalDeckPoint c a b hb))
      rw [hbase]
      nth_rw 1 [hother]
      rw [add_assoc,← two_nsmul,
        originalCoverPhysicalDeckPoint_two_nsmul,add_zero]
    exact iff_of_true hmem hx

/-- Deck translation leaves the ORIGINAL base quotient map
unchanged, pointwise on every physical complex quotient point. -/
theorem originalSpinPhysicalDeck_base_invariant
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalCoverPhysicalToBaseHom c a b hb
      (originalCoverPhysicalDeckHomeomorph c a b hb x) =
    originalCoverPhysicalToBaseHom c a b hb x := by
  rw [originalSpinPhysicalDeckHomeomorph_eq_add]
  exact originalCoverPhysicalToBase_deck_invariant c a b hb x

/-- The preimage of the first-sheet piece of a BOREL base set
under the geometric physical deck is exactly the
complementary second-sheet piece over the SAME base set. -/
theorem originalSpinBorelFirstSheet_deck_preimage
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (A : Set (OriginalSpinGeometricBase a b hb)) :
    (originalCoverPhysicalDeckHomeomorph c a b hb) ⁻¹'
      (originalSpinBorelFirstSheet c a b hb ∩
        originalCoverPhysicalToBaseHom c a b hb ⁻¹' A) =
      (originalSpinBorelFirstSheet c a b hb)ᶜ ∩
        originalCoverPhysicalToBaseHom c a b hb ⁻¹' A := by
  ext x
  simp only [mem_preimage,mem_inter_iff,mem_compl_iff]
  rw [originalSpinBorelFirstSheet_deck_compl,
    originalSpinPhysicalDeck_base_invariant]

/-- MEASURE-THEORETIC heart of the exact finite two-sheet disintegration.
Under TRUE physical Haar area the two Borel sheets over
any Borel base set A have EQUAL measure, because the
original physical deck map is area preserving and
exchanges the sheets over the same original base points. -/
theorem originalSpinBorelFirstSecond_measure_eq
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (A : Set (OriginalSpinGeometricBase a b hb))
    (hA : MeasurableSet A) :
    (originalCoverPhysicalQuotientArea c a b hb)
      (originalSpinBorelFirstSheet c a b hb ∩
        originalCoverPhysicalToBaseHom c a b hb ⁻¹' A) =
    (originalCoverPhysicalQuotientArea c a b hb)
      ((originalSpinBorelFirstSheet c a b hb)ᶜ ∩
        originalCoverPhysicalToBaseHom c a b hb ⁻¹' A) := by
  let μ := originalCoverPhysicalQuotientArea c a b hb
  let D := originalCoverPhysicalDeckHomeomorph c a b hb
  let F := originalSpinBorelFirstSheet c a b hb
  let P := originalCoverPhysicalToBaseHom c a b hb
  have hset : MeasurableSet (F ∩ P ⁻¹' A) :=
    (originalSpinBorelFirstSheet_measurable c a b hb).inter
      (hA.preimage
        (originalCoverPhysicalToBaseHom_continuous c a b hb).measurable)
  calc
    μ (F ∩ P ⁻¹' A) =
      μ (D ⁻¹' (F ∩ P ⁻¹' A)) := by
        rw [← Measure.map_apply
          (originalSpinPhysicalDeck_measurePreserving c a b hb).measurable
          hset,
          (originalSpinPhysicalDeck_measurePreserving c a b hb).map_eq]
    _ = μ (Fᶜ ∩ P ⁻¹' A) := by
      rw [originalSpinBorelFirstSheet_deck_preimage]

/-- EXACT geometric finite-cover area formula: twice the
original PHYSICAL normalized covering measure of the
chosen Borel sheet over A equals the independently
constructed ORIGINAL BASE normalized Euclidean area of A.

This follows from genuine two-sheet deck symmetry,
area preservation, and original-cover base pushforward.
It is NOT an assumed equal-sheet disintegration premise. -/
theorem originalSpinBorelFirstSheet_twice_area
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (A : Set (OriginalSpinGeometricBase a b hb))
    (hA : MeasurableSet A) :
    (2 : ℝ≥0∞) *
      (originalCoverPhysicalQuotientArea c a b hb)
        (originalSpinBorelFirstSheet c a b hb ∩
          originalCoverPhysicalToBaseHom c a b hb ⁻¹' A) =
      (flatComplexQuotientArea a b hb.ne') A := by
  let μ := originalCoverPhysicalQuotientArea c a b hb
  let ν := flatComplexQuotientArea a b hb.ne'
  let S := originalSpinBorelFirstSheet c a b hb
  let P := originalCoverPhysicalToBaseHom c a b hb
  have hsplit :=
    measure_inter_add_diff
      (μ := μ) (P ⁻¹' A)
      (originalSpinBorelFirstSheet_measurable c a b hb)
  have hsame :=
    originalSpinBorelFirstSecond_measure_eq c a b hb A hA
  have hsdiff : (originalCoverPhysicalToBaseHom c a b hb ⁻¹' A) \
      originalSpinBorelFirstSheet c a b hb =
      (originalSpinBorelFirstSheet c a b hb)ᶜ ∩
        originalCoverPhysicalToBaseHom c a b hb ⁻¹' A := by
    ext x
    simp [Set.mem_diff, and_comm]
  rw [inter_comm,hsdiff,← hsame] at hsplit
  have hPush : μ (P ⁻¹' A) = ν A := by
    rw [← Measure.map_apply
      (originalCoverPhysicalToBase_measurePreserving c a b hb).measurable hA,
      (originalCoverPhysicalToBase_measurePreserving c a b hb).map_eq]
  rw [hPush] at hsplit
  simpa only [two_mul] using hsplit

/-- The chosen ORIGINAL Borel sheet has exactly HALF of
the normalized physical double-cover Euclidean area,
not zero: 2 μ_cover(S)=1. -/
theorem originalSpinBorelFirstSheet_half_probability
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (2 : ℝ≥0∞) *
      (originalCoverPhysicalQuotientArea c a b hb)
        (originalSpinBorelFirstSheet c a b hb) = 1 := by
  have h := originalSpinBorelFirstSheet_twice_area
    c a b hb Set.univ MeasurableSet.univ
  simpa only [preimage_univ,inter_univ,
    (flatComplexQuotientArea_probability a b hb.ne').measure_univ] using h

/-- For arbitrary PHYSICAL Borel A, selecting the
corresponding original base points means taking
the original first covering sheet inside A.
This is an equality of ACTUAL point sets, not
only an equality almost everywhere. -/
theorem originalSpinBorelFirstSheet_selector_preimage
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (A : Set (OriginalSpinPhysicalCover c a b hb)) :
    (originalSpinBorelFirstSheet c a b hb ∩
      originalCoverPhysicalToBaseHom c a b hb ⁻¹'
        (originalSpinBorelPhysicalLift c a b hb ⁻¹' A)) =
      originalSpinBorelFirstSheet c a b hb ∩ A := by
  ext x
  constructor
  · rintro ⟨hS,hA⟩
    change x = originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb x) at hS
    exact ⟨hS,hS ▸ hA⟩
  · rintro ⟨hS,hA⟩
    change x = originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb x) at hS
    refine ⟨hS, ?_⟩
    show originalSpinBorelPhysicalLift c a b hb
      (originalCoverPhysicalToBaseHom c a b hb x) ∈ A
    rw [← hS]; exact hA

/-- STRONG original measurable-gauge measure identity:
the pushforward of ORIGINAL BASE normalized area under
the explicit measurable section sigma is EXACTLY twice
the restriction of the original PHYSICAL normalized
Euclidean-area measure to its Borel chosen sheet.

This proves the map is nonsingular on measure classes.
The measurable selector therefore CAN be used with
actual L2 representatives (unlike evaluating along an
arbitrary unproved Classical.choice section). -/
theorem originalSpinBorelLift_map_area
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Measure.map (originalSpinBorelPhysicalLift c a b hb)
      (flatComplexQuotientArea a b hb.ne') =
    (2 : ℝ≥0∞) •
      (originalCoverPhysicalQuotientArea c a b hb).restrict
        (originalSpinBorelFirstSheet c a b hb) := by
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply (originalSpinBorelPhysicalLift_measurable
    c a b hb) hA]
  have hS := originalSpinBorelFirstSheet_twice_area
    c a b hb (originalSpinBorelPhysicalLift c a b hb ⁻¹' A)
      (hA.preimage (originalSpinBorelPhysicalLift_measurable c a b hb))
  rw [originalSpinBorelFirstSheet_selector_preimage] at hS
  rw [Measure.smul_apply,
    Measure.restrict_apply hA]
  simpa [inter_comm] using hS.symm

end ArithCoh.Jorgenson.ForwardFlatTorus
