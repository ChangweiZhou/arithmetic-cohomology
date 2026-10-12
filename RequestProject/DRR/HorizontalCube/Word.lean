module

public import RequestProject.DRR.HorizontalCube.CrossEffect

/-!
# Proven CUBE on arbitrary finite horizontal divisor words

Every word is realized as a tensor product of actual signed divisor line
sheaves. Its determinant cross-effect is proved to equal a product of actual
finite-flat restricted norms. Thus CUBE is a conclusion, not a structure field.
An explicit sheaf isomorphism transfers this conclusion to a represented line.
No theorem that all line bundles admit such a presentation is assumed or proved.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.HorizontalCube

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

def wordLine : List (HorizontalStep C) → CurveLine C
  | [] => unitLine C
  | s :: w => (s.line C).tensor C (wordLine w)

def wordCost (N : CurveLine C) : List (HorizontalStep C) → CommRing.Pic (𝓞 K)
  | [] => 1
  | s :: w => s.cost C N * wordCost N w

/-- The actual determinant cross-effect of a word is its product of restricted norms. -/
theorem word_cross (w : List (HorizontalStep C)) (N : CurveLine C) :
    (wordLine C w).cross C N = wordCost C N w := by
  induction w with
  | nil => exact cross_unit_left C N
  | cons s w ih =>
    rw [wordLine, s.cross_tensor_left, ih, wordCost, mul_comm]

theorem wordCost_tensor (w : List (HorizontalStep C)) (L M : CurveLine C) :
    wordCost C (L.tensor C M) w = wordCost C L w * wordCost C M w := by
  induction w with
  | nil => simp [wordCost]
  | cons s w ih =>
    rw [wordCost, s.cost_tensor, ih, wordCost, wordCost]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel

/-- Horizontal CUBE holds in the other slot for arbitrary two background lines. -/
theorem word_cube (w : List (HorizontalStep C)) (L M : CurveLine C) :
    (wordLine C w).cross C (L.tensor C M) =
      (wordLine C w).cross C L * (wordLine C w).cross C M := by
  rw [word_cross, wordCost_tensor, word_cross, word_cross]

theorem word_cube_left (w : List (HorizontalStep C)) (L M : CurveLine C) :
    (L.tensor C M).cross C (wordLine C w) =
      L.cross C (wordLine C w) * M.cross C (wordLine C w) := by
  rw [cross_symm, word_cube, cross_symm C (wordLine C w) L,
    cross_symm C (wordLine C w) M]

/-- The norm expression is independent of the word under an actual line-sheaf isomorphism. -/
theorem wordCost_congr (w v : List (HorizontalStep C))
    (e : (wordLine C w).sheaf ≅ (wordLine C v).sheaf) (N : CurveLine C) :
    wordCost C N w = wordCost C N v := by
  rw [← word_cross, ← word_cross]
  exact cross_congr C e (Iso.refl N.sheaf)

theorem word_reciprocity (w v : List (HorizontalStep C)) :
    wordCost C (wordLine C v) w = wordCost C (wordLine C w) v := by
  rw [← word_cross, ← word_cross, cross_symm]

/-- Concatenation is represented by an actual tensor isomorphism. -/
def wordAppendIso (w v : List (HorizontalStep C)) :
    (wordLine C (w ++ v)).sheaf ≅ ((wordLine C w).tensor C (wordLine C v)).sheaf := by
  induction w with
  | nil => exact (tensorUnitIso C (wordLine C v)).symm
  | cons s w ih =>
    exact sheafTensorIso (Iso.refl (s.line C).sheaf) ih ≪≫
      (tensorAssocLineIso _ _ _ (s.line C).rankOne (wordLine C w).rankOne
        (wordLine C v).rankOne).symm

theorem wordCost_append (w v : List (HorizontalStep C)) (N : CurveLine C) :
    wordCost C N (w ++ v) = wordCost C N w * wordCost C N v := by
  induction w with
  | nil => simp [wordCost]
  | cons s w ih => simp only [List.cons_append, wordCost, ih, mul_assoc]

theorem word_cube_append (w v : List (HorizontalStep C)) (N : CurveLine C) :
    (wordLine C (w ++ v)).cross C N =
      (wordLine C w).cross C N * (wordLine C v).cross C N := by
  rw [word_cross, wordCost_append, word_cross, word_cross]

/-- An actual geometric presentation, carrying no CUBE or determinant equality. -/
structure HorizontalPresentation (L : CurveLine C) where
  word : List (HorizontalStep C)
  iso : (wordLine C word).sheaf ≅ L.sheaf

/-! The horizontal-presentation class is closed under genuine line-sheaf
isomorphism and tensor product. Both producers are defined from the original
signed divisor words, not an assumed presentation-existence theorem. -/

/-- Transport a geometric horizontal presentation across a sheaf isomorphism. -/
def horizontalPresentationTransport {L M : CurveLine C}
    (hL : HorizontalPresentation C L) (e : L.sheaf ≅ M.sheaf) :
    HorizontalPresentation C M where
  word := hL.word
  iso := hL.iso ≪≫ e

/-- Tensor two geometric horizontal presentations by concatenating their
actual signed divisor words and composing their sheaf tensor isomorphisms. -/
def horizontalPresentationTensor {L M : CurveLine C}
    (hL : HorizontalPresentation C L) (hM : HorizontalPresentation C M) :
    HorizontalPresentation C (L.tensor C M) where
  word := hL.word ++ hM.word
  iso := wordAppendIso C hL.word hM.word ≪≫ sheafTensorIso hL.iso hM.iso

/-- CUBE for a presented line follows from insertion and norms. -/
theorem cube_of_horizontalPresentation (L : CurveLine C)
    (hL : HorizontalPresentation C L) (M N : CurveLine C) :
    L.cross C (M.tensor C N) = L.cross C M * L.cross C N := by
  calc
    _ = (wordLine C hL.word).cross C (M.tensor C N) :=
      cross_congr C hL.iso.symm (Iso.refl _)
    _ = (wordLine C hL.word).cross C M * (wordLine C hL.word).cross C N :=
      word_cube C hL.word M N
    _ = _ := by rw [cross_congr C hL.iso (Iso.refl M.sheaf),
      cross_congr C hL.iso (Iso.refl N.sheaf)]

end ArithCoh.DRR.HorizontalCube
