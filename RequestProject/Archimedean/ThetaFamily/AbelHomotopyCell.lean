module

public import RequestProject.Archimedean.ThetaFamily.AbelHomotopyEdges

/-!
# Cancellation around an actual homotopy cell

All four edges lie in the same actual chart disk. The proved local expression
for vertical path integrals and the literal row increments reduce the cell
identity to four-corner cancellation in the complex dual.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance abelHomotopyCellPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The integral of the literal vertical edge at a grid column. -/
def AbelHomotopyGrid.verticalIntegral
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i : Fin G.length) (j : ℕ) :
    Forms →ₗ[ℂ] ℂ :=
  abelPathIntegral C σ hSmooth
    ((H.toHomotopy.evalAt (G.time j)).subpath (G.time i) (G.time (i + 1)))

/-- Top minus bottom equals right minus left for each actual grid cell. -/
theorem AbelHomotopyGrid.cell_difference
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i j : Fin G.length) :
    (G.rowSubdivision i (G.time (i + 1)) ⟨G.monotone (Nat.le_succ i), le_rfl⟩).segmentIncrement j -
      (G.rowSubdivision i (G.time i) ⟨le_rfl, G.monotone (Nat.le_succ i)⟩).segmentIncrement j =
        G.verticalIntegral i (j + 1) - G.verticalIntegral i j := by
  have hleft := abelPathIntegral_eq_chartIncrement C σ hSmooth
    ((H.toHomotopy.evalAt (G.time j)).subpath (G.time i) (G.time (i + 1)))
    (G.disk i j) (G.vertical_range i j (G.time j) ⟨le_rfl, G.monotone (Nat.le_succ j)⟩)
  have hright := abelPathIntegral_eq_chartIncrement C σ hSmooth
    ((H.toHomotopy.evalAt (G.time (j + 1))).subpath (G.time i) (G.time (i + 1)))
    (G.disk i j) (G.vertical_range i j (G.time (j + 1)) ⟨G.monotone (Nat.le_succ j), le_rfl⟩)
  dsimp only [AbelHomotopyGrid.verticalIntegral]
  rw [hright, hleft]
  simp only [AbelPathSubdivision.segmentIncrement, AbelHomotopyGrid.rowSubdivision,
    localAbelChartIncrement, Path.Homotopy.eval_apply, ContinuousMap.Homotopy.evalAt_apply,
    ContinuousMap.Homotopy.curry_apply]
  abel

end ArithCoh.Archimedean.ThetaFamily
