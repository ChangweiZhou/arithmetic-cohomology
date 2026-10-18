module

public import RequestProject.Archimedean.ThetaFamily.AbelHomotopyGrid

/-!
# Literal row subdivisions and vertical edges of an Abel homotopy grid

Rows inherit the actual cell disks; vertical edges are subpaths of Mathlib's
literal evaluation paths. The only vanishing used at the boundary is the
proved integral of an actual constant path.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelHomotopyEdgesPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A constant actual path has zero integral, directly from a disk at its value. -/
theorem abelPathIntegral_eq_zero_of_constant {p q : ComplexRationalPoint C σ}
    (γ : Path p q) (x : ComplexRationalPoint C σ) (hγ : ∀ t, γ t = x) :
    abelPathIntegral C σ hSmooth γ = 0 := by
  have hp : p = x := γ.source.symm.trans (hγ 0)
  have hq : q = x := γ.target.symm.trans (hγ 1)
  subst p
  subst q
  obtain ⟨D, hx⟩ := exists_abelChartDisk_at C σ hSmooth x
  have hd : range γ ⊆ D.domain C σ hSmooth := by
    rintro _ ⟨t, rfl⟩
    simpa only [hγ t] using hx
  rw [abelPathIntegral_eq_chartIncrement C σ hSmooth γ D hd]
  exact sub_self _

variable {C σ hSmooth}

/-- Any row within one grid strip is genuinely subordinate to its cell disks. -/
def AbelHomotopyGrid.rowSubdivision
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i : Fin G.length) (a : unitInterval)
    (ha : a ∈ Icc (G.time i) (G.time (i + 1))) :
    AbelPathSubdivision C σ hSmooth (H.eval a) where
  time := G.time
  length := G.length
  first := G.first
  last := G.last
  monotone := G.monotone
  disk := fun j => G.disk i j
  subordinate := fun j _ hz => G.subordinate i j ⟨ha, hz⟩

/-- A literal vertical path edge within a cell lies in that cell's actual disk. -/
theorem AbelHomotopyGrid.vertical_range
    {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q} {H : γ₀.Homotopy γ₁}
    (G : AbelHomotopyGrid C σ hSmooth H) (i j : Fin G.length) (s : unitInterval)
    (hs : s ∈ Icc (G.time j) (G.time (j + 1))) :
    range ((H.toHomotopy.evalAt s).subpath (G.time i) (G.time (i + 1))) ⊆
      (G.disk i j).domain C σ hSmooth := by
  rw [(H.toHomotopy.evalAt s).range_subpath_of_le _ _ (G.monotone (Nat.le_succ i))]
  rintro _ ⟨t, ht, rfl⟩
  exact G.subordinate i j ⟨ht, hs⟩

end ArithCoh.Archimedean.ThetaFamily
