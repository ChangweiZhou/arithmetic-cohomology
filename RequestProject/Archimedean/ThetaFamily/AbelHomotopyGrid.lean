module

public import RequestProject.Archimedean.ThetaFamily.AbelPathIntegral

/-!
# Actual finite Abel disks for a continuous homotopy

The compact square subdivision theorem is applied to the inverse image of the
actual Abel disk cover. No cell containment or subdivision witness is assumed.
The common sequence in both coordinates is convenient for later telescoping.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance abelHomotopyGridPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A finite square grid subordinate to actual chart disks along a homotopy. -/
structure AbelHomotopyGrid {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q}
    (H : γ₀.Homotopy γ₁) where
  time : ℕ → unitInterval
  length : ℕ
  first : time 0 = 0
  last : time length = 1
  monotone : Monotone time
  disk : Fin length → Fin length → AbelChartDisk C σ hSmooth
  subordinate : ∀ i j : Fin length,
    MapsTo H (Icc (time i) (time (i + 1)) ×ˢ Icc (time j) (time (j + 1)))
      ((disk i j).domain C σ hSmooth)

/-- Every actual continuous endpoint-fixed homotopy has such a grid. -/
theorem abelHomotopyGrid_nonempty {p q : ComplexRationalPoint C σ} {γ₀ γ₁ : Path p q}
    (H : γ₀.Homotopy γ₁) : Nonempty (AbelHomotopyGrid C σ hSmooth H) := by
  let U : AbelChartDisk C σ hSmooth → Set (unitInterval × unitInterval) :=
    fun D => H ⁻¹' D.domain C σ hSmooth
  have hU (D) : IsOpen (U D) :=
    (AbelChartDisk.isOpen_domain C σ hSmooth D).preimage H.continuous
  have hcover : univ ⊆ ⋃ D, U D := by
    intro t _
    obtain ⟨D, ht⟩ := exists_abelChartDisk_at C σ hSmooth (H t)
    exact mem_iUnion.mpr ⟨D, ht⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hcell⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hU hcover
  exact ⟨{
    time := t
    length := n
    first := ht0
    last := hn n le_rfl
    monotone := hmono
    disk := fun i j => (hcell i j).choose
    subordinate := fun i j => (hcell i j).choose_spec }⟩

end ArithCoh.Archimedean.ThetaFamily
