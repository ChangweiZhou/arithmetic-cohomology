import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleProper
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSections
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Topology.Sets.Closeds

/-!
# Every fibre of the ACTUAL universal ordered double point has ≤ 2 points

This is a source-level scheme-theoretic result on the genuine
original ordered parameter scheme B=X_ℂ×_S X_ℂ.

The defining ideal sheaf of D2⊂T is the product of the
two actual closed tautological section ideals s1.ker*s2.ker.
The original ideal-sheaf support law and the closedness
of each section imply the ACTUAL topological support is the
union of the two original section images:

  range(D2→T) = range(s1) ∪ range(s2).

The original relative projection T→B sends s_i(b) to b.
Its restriction D2→B therefore has, over each genuine
scheme point b of B, only the TWO candidate points
j1(b) and j2(b), where j_i:B→D2 are the previously
constructed canonical scheme-theoretic lifts.

We construct the literal set inclusion of a fibre into
that two-element set; thus fibre FINITENESS follows
without supposing a finite-flat rank, separate reducedness
of the colliding fibre, or any numerical intersection formula.

Combining with the already constructed PROPER morphism and
the pinned Mathlib Zariski-main theorem, this yields
a genuine FINITE morphism D2→B. The different FLATNESS
and relative length-two sheaf basis conditions remain open.

No Lean compilation or new branch; all these are source drafts.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- True topological support of the original relative double point:
exact union of the images of the two ACTUAL tautological closed
sections of the original base-changed complex curve. -/
theorem complexFibreOriginalOrderedDouble_range_eq_sections :
    Set.range (complexFibreOriginalOrderedDoubleImmersion C σ) =
      Set.range (complexFibreOriginalOrderedDoubleSectionFirst C σ) ∪
      Set.range (complexFibreOriginalOrderedDoubleSectionSecond C σ) := by
  let s1 := complexFibreOriginalOrderedDoubleSectionFirst C σ
  let s2 := complexFibreOriginalOrderedDoubleSectionSecond C σ
  let I := complexFibreOriginalOrderedDoubleIdeal C σ
  letI : IsClosedImmersion s1 :=
    complexFibreOriginalOrderedDoubleSectionFirst_isClosed C σ
  letI : IsClosedImmersion s2 :=
    complexFibreOriginalOrderedDoubleSectionSecond_isClosed C σ
  have h1 :
      ((s1.ker).support :
        Set (complexFibreOriginalOrderedDoubleTotal C σ)) =
          Set.range s1 := by
    rw [Scheme.Hom.support_ker]
    exact s1.isClosedEmbedding.isClosed_range.closure_eq
  have h2 :
      ((s2.ker).support :
        Set (complexFibreOriginalOrderedDoubleTotal C σ)) =
          Set.range s2 := by
    rw [Scheme.Hom.support_ker]
    exact s2.isClosedEmbedding.isClosed_range.closure_eq
  have hI :
      (I.support : Set (complexFibreOriginalOrderedDoubleTotal C σ)) =
        (s1.ker.support : Set (complexFibreOriginalOrderedDoubleTotal C σ)) ∪
        (s2.ker.support : Set (complexFibreOriginalOrderedDoubleTotal C σ)) := by
    change
      (((s1.ker * s2.ker).support) :
        Set (complexFibreOriginalOrderedDoubleTotal C σ)) = _
    rw [Scheme.IdealSheafData.support_mul]
    rfl
  calc
    Set.range (complexFibreOriginalOrderedDoubleImmersion C σ) =
        (I.support : Set (complexFibreOriginalOrderedDoubleTotal C σ)) :=
      Scheme.IdealSheafData.range_subschemeι
    _ = _ := by rw [hI, h1, h2]

/-- A fibre of the REAL original ordered double-point morphism
contains NO points other than the two canonical lifted tautological
points j1(b) and j2(b). They may coincide, as they must on
the diagonal where the quotient retains a nonreduced thickness. -/
theorem complexFibreOriginalOrderedDouble_fibre_subset_two_sections
    (b : complexFibreOriginalOrderedPairBase C σ) :
    ((complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹' {b}) ⊆
      {complexFibreOriginalOrderedDoubleFirstSection C σ b,
       complexFibreOriginalOrderedDoubleSecondSection C σ b} := by
  let D := complexFibreOriginalOrderedDoubleScheme C σ
  let B := complexFibreOriginalOrderedPairBase C σ
  let T := complexFibreOriginalOrderedDoubleTotal C σ
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s1 := complexFibreOriginalOrderedDoubleSectionFirst C σ
  let s2 := complexFibreOriginalOrderedDoubleSectionSecond C σ
  let j1 := complexFibreOriginalOrderedDoubleFirstSection C σ
  let j2 := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  have hι : Function.Injective i := i.isClosedEmbedding.injective
  have hπ1 (c : B) : π (s1 c) = c := by
    have h := congrArg (fun g : B ⟶ B => g c)
      (complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ)
    exact h
  have hπ2 (c : B) : π (s2 c) = c := by
    have h := congrArg (fun g : B ⟶ B => g c)
      (complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ)
    exact h
  have hi1 (c : B) : i (j1 c) = s1 c :=
    congrArg (fun g : B ⟶ T => g c)
      (complexFibreOriginalOrderedDoubleFirstSection_fac C σ)
  have hi2 (c : B) : i (j2 c) = s2 c :=
    congrArg (fun g : B ⟶ T => g c)
      (complexFibreOriginalOrderedDoubleSecondSection_fac C σ)
  intro x hx
  have hxπ : π (i x) = b := by
    exact hx
  have hxRange : i x ∈ Set.range s1 ∪ Set.range s2 := by
    rw [← complexFibreOriginalOrderedDouble_range_eq_sections C σ]
    exact ⟨x, rfl⟩
  rcases hxRange with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hcb : c = b := by
      calc
        c = π (s1 c) := (hπ1 c).symm
        _ = π (i x) := by rw [hc]
        _ = b := hxπ
    have hx1 : x = j1 b := by
      apply hι
      calc
        i x = s1 c := hc.symm
        _ = s1 b := by rw [hcb]
        _ = i (j1 b) := (hi1 b).symm
    exact Set.mem_insert_iff.mpr (Or.inl hx1)
  · have hcb : c = b := by
      calc
        c = π (s2 c) := (hπ2 c).symm
        _ = π (i x) := by rw [hc]
        _ = b := hxπ
    have hx2 : x = j2 b := by
      apply hι
      calc
        i x = s2 c := hc.symm
        _ = s2 b := by rw [hcb]
        _ = i (j2 b) := (hi2 b).symm
    exact Set.mem_insert_iff.mpr (Or.inr (by simpa using hx2))

/-- FINITE TOPOLOGICAL FIBRES of the actual original scheme
D2→B, proved from its real global support and two tautological
scheme sections, not from a chosen finite index set. -/
theorem complexFibreOriginalOrderedDouble_finiteFibres :
    ∀ b : complexFibreOriginalOrderedPairBase C σ,
      ((complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹' {b}).Finite := by
  intro b
  exact (Set.finite_insert _ (Set.finite_singleton _)).subset
    (complexFibreOriginalOrderedDouble_fibre_subset_two_sections C σ b)

/-- The genuine UNIVERSAL ORDERED double-point scheme on the
original complex fibre is FINITE over its original ordered
pair parameter base: its morphism is already proved proper and
has the just-proved finite fibres, so Zariski main applies.

This is FINITENESS, not yet flatness or constant relative length 2. -/
theorem complexFibreOriginalOrderedDoubleToParameters_isFinite :
    IsFinite (complexFibreOriginalOrderedDoubleToParameters C σ) :=
  complexFibreOriginalOrderedDoubleToParameters_isFinite_of_finiteFibres
    C σ (complexFibreOriginalOrderedDouble_finiteFibres C σ)

end ArithCoh.Archimedean
