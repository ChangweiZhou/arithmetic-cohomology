module

public import RequestProject.Archimedean.ThetaFamily.AbelHomotopyCell

/-!
# Cancellation across each actual homotopy strip

The vertical edges at the endpoints are constant paths. Summing the proved
cell identities cancels all interior vertical integrals and proves equality
of the actual integral on adjacent rows, without a concatenation premise.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance abelHomotopyStripPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The first vertical edge has the fixed source value of the actual homotopy. -/
theorem AbelHomotopyGrid.verticalIntegral_first
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i : Fin G.length) :
    G.verticalIntegral i 0 = 0 := by
  dsimp only [AbelHomotopyGrid.verticalIntegral]
  apply abelPathIntegral_eq_zero_of_constant C σ hSmooth _ p
  intro t
  change H (_, G.time 0) = p
  rw [G.first]
  exact H.source _

/-- The last vertical edge has the fixed target value of the actual homotopy. -/
theorem AbelHomotopyGrid.verticalIntegral_last
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i : Fin G.length) :
    G.verticalIntegral i G.length = 0 := by
  dsimp only [AbelHomotopyGrid.verticalIntegral]
  apply abelPathIntegral_eq_zero_of_constant C σ hSmooth _ q
  intro t
  change H (_, G.time G.length) = q
  rw [G.last]
  exact H.target _

/-- Adjacent rows have equal actual integrals by finite cell cancellation. -/
theorem AbelHomotopyGrid.adjacent_rows
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i : Fin G.length) :
    abelPathIntegral C σ hSmooth (H.eval (G.time (i + 1))) =
      abelPathIntegral C σ hSmooth (H.eval (G.time i)) := by
  let S₀ := G.rowSubdivision i (G.time i) ⟨le_rfl, G.monotone (Nat.le_succ i)⟩
  let S₁ := G.rowSubdivision i (G.time (i + 1)) ⟨G.monotone (Nat.le_succ i), le_rfl⟩
  have hd : S₁.sum - S₀.sum = 0 := by
    calc
      S₁.sum - S₀.sum =
          ∑ j : Fin G.length, (S₁.segmentIncrement j - S₀.segmentIncrement j) :=
        (Finset.sum_sub_distrib (fun j : Fin G.length => S₁.segmentIncrement j)
          (fun j => S₀.segmentIncrement j)).symm
      _ = ∑ j : Fin G.length, (G.verticalIntegral i (j + 1) - G.verticalIntegral i j) :=
        Finset.sum_congr rfl (fun j _ => G.cell_difference i j)
      _ = G.verticalIntegral i G.length - G.verticalIntegral i 0 := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j => G.verticalIntegral i (j + 1) - G.verticalIntegral i j) G.length]
        exact Finset.sum_range_sub (G.verticalIntegral i) G.length
      _ = 0 := by rw [G.verticalIntegral_last, G.verticalIntegral_first, sub_self]
  calc
    abelPathIntegral C σ hSmooth (H.eval (G.time (i + 1))) = S₁.sum :=
      abelPathIntegral_eq_sum C σ hSmooth _ S₁
    _ = S₀.sum := sub_eq_zero.mp hd
    _ = abelPathIntegral C σ hSmooth (H.eval (G.time i)) :=
      (abelPathIntegral_eq_sum C σ hSmooth _ S₀).symm

end ArithCoh.Archimedean.ThetaFamily
