module

public import RequestProject.Archimedean.ThetaFamily.AbelConcatSubdivision

/-!
# Additivity of the actual Abel integral under path concatenation

The appended subdivision is genuinely adapted to the literal concatenated
path. Its two families of increments are the original increments, by the
closed-half evaluation identities. Splitting the finite sum proves additivity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance abelConcatenationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem AbelPathSubdivision.append_increment_left
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ)
    (i : Fin S.length) :
    (S.append T).segmentIncrement (Fin.castAdd T.length i) = S.segmentIncrement i := by
  ext ω
  simp only [AbelPathSubdivision.segmentIncrement, AbelPathSubdivision.append,
    Fin.append_left, Fin.val_castAdd, localAbelChartIncrement,
    abelConcatTimes_left S.time T.time S.length S.last T.first i.isLt.le,
    abelConcatTimes_left S.time T.time S.length S.last T.first (Nat.succ_le_of_lt i.isLt),
    path_trans_abelLeftHalf, LinearMap.sub_apply, localAbelDualLift_apply] <;> rfl

theorem AbelPathSubdivision.append_increment_right
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ)
    (j : Fin T.length) :
    (S.append T).segmentIncrement (Fin.natAdd S.length j) = T.segmentIncrement j := by
  ext ω
  simp only [AbelPathSubdivision.segmentIncrement, AbelPathSubdivision.append,
    Fin.append_right, Fin.val_natAdd, localAbelChartIncrement, Nat.add_assoc,
    abelConcatTimes_right, path_trans_abelRightHalf, LinearMap.sub_apply, localAbelDualLift_apply] <;> rfl

/-- The literal finite appended sum splits into the original two sums. -/
theorem AbelPathSubdivision.append_sum
    {p q r : ComplexRationalPoint C σ} {γ : Path p q} {δ : Path q r}
    (S : AbelPathSubdivision C σ hSmooth γ) (T : AbelPathSubdivision C σ hSmooth δ) :
    (S.append T).sum = S.sum + T.sum := by
  change (∑ k : Fin (S.length + T.length), (S.append T).segmentIncrement k) = _
  rw [Fin.sum_univ_add]
  simp only [S.append_increment_left T, S.append_increment_right T]
  rfl

/-- Additivity for arbitrary actual continuous composable paths. -/
theorem abelPathIntegral_trans
    {p q r : ComplexRationalPoint C σ} (γ : Path p q) (δ : Path q r) :
    abelPathIntegral C σ hSmooth (γ.trans δ) =
      abelPathIntegral C σ hSmooth γ + abelPathIntegral C σ hSmooth δ := by
  obtain ⟨S⟩ := abelPathSubdivision_nonempty C σ hSmooth γ
  obtain ⟨T⟩ := abelPathSubdivision_nonempty C σ hSmooth δ
  rw [abelPathIntegral_eq_sum C σ hSmooth (γ.trans δ) (S.append T),
    abelPathIntegral_eq_sum C σ hSmooth γ S, abelPathIntegral_eq_sum C σ hSmooth δ T]
  exact S.append_sum T

end ArithCoh.Archimedean.ThetaFamily
