module

public import RequestProject.Archimedean.ThetaFamily.AbelConcatTimes
public import RequestProject.Archimedean.ThetaFamily.AbelPathHomotopyInvariance
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Actual adapted subdivisions of concatenated paths

The appended disk tuple and the two literal half-interval evaluations prove
subordination to the original concatenated path. The seam is included in both
closed-half identities, so no exceptional choice or strict subdivision is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance abelConcatPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The left segments remain subordinate to their actual original disks. -/
theorem AbelPathSubdivision.concat_left_subordinate
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ)
    (i : Fin S.length) :
    MapsTo (γ.trans δ)
      (Icc (abelConcatTimes S.time T.time S.length i)
        (abelConcatTimes S.time T.time S.length (i + 1)))
      ((S.disk i).domain C σ hSmooth) := by
  intro u hu
  rw [abelConcatTimes_left S.time T.time S.length S.last T.first i.isLt.le,
    abelConcatTimes_left S.time T.time S.length S.last T.first (Nat.succ_le_of_lt i.isLt)] at hu
  obtain ⟨t, ht, rfl⟩ := exists_abelLeftHalf_preimage hu
  rw [path_trans_abelLeftHalf]
  exact S.subordinate i ht

/-- The right segments remain subordinate, including their first seam point. -/
theorem AbelPathSubdivision.concat_right_subordinate
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ)
    (j : Fin T.length) :
    MapsTo (γ.trans δ)
      (Icc (abelConcatTimes S.time T.time S.length (S.length + j))
        (abelConcatTimes S.time T.time S.length (S.length + j + 1)))
      ((T.disk j).domain C σ hSmooth) := by
  intro u hu
  rw [Nat.add_assoc, abelConcatTimes_right, abelConcatTimes_right] at hu
  obtain ⟨t, ht, rfl⟩ := exists_abelRightHalf_preimage hu
  rw [path_trans_abelRightHalf]
  exact T.subordinate j ht

/-- The literal appended subdivision for the actual concatenated path. -/
def AbelPathSubdivision.append
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ) :
    AbelPathSubdivision C σ hSmooth (γ.trans δ) where
  time := abelConcatTimes S.time T.time S.length
  length := S.length + T.length
  first := abelConcatTimes_first S.time T.time S.length S.first S.last T.first
  last := abelConcatTimes_last S.time T.time S.length T.length T.last
  monotone := abelConcatTimes_monotone S.time T.time S.length S.monotone T.monotone
  disk := Fin.append S.disk T.disk
  subordinate := by
    refine (Fin.forall_fin_add (m := S.length) (n := T.length) _).mpr ?_
    constructor
    · intro i
      simpa only [Fin.append_left] using S.concat_left_subordinate T i
    · intro j
      simpa only [Fin.append_right] using S.concat_right_subordinate T j

end ArithCoh.Archimedean.ThetaFamily
