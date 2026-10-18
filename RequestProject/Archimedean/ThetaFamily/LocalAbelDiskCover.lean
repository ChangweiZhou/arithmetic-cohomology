module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelPathIncrement
public import Mathlib.Topology.UnitInterval

/-!
# The actual Abel disk cover and finite path subdivisions

The actual unit-line frame atlas and open coordinate targets construct the
disk cover, independently of the differential. Compactness of the unit
interval then gives finite subdivisions subordinate to these actual disks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance localAbelDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A subordinate disk in an actual chart, carrying no chosen form or primitive. -/
structure AbelChartDisk where
  chart : I
  center : ℂ
  radius : ℝ
  positive : 0 < radius
  subordinate : ball center radius ⊆ (φ chart).target

/-- The actual physical domain of a subordinate chart disk. -/
def AbelChartDisk.domain (D : AbelChartDisk C σ hSmooth) :
    Set (ComplexRationalPoint C σ) :=
  localAbelChartDisk C σ hSmooth D.chart D.center D.radius

theorem AbelChartDisk.isOpen_domain (D : AbelChartDisk C σ hSmooth) :
    IsOpen (D.domain C σ hSmooth) :=
  localAbelChartDisk_isOpen C σ hSmooth D.chart D.center D.radius

/-- Every actual curve point is in one of these disks; the unit frame and
radius are obtained from the original geometric and open-target APIs. -/
theorem exists_abelChartDisk_at (p : ComplexRationalPoint C σ) :
    ∃ D : AbelChartDisk C σ hSmooth, p ∈ D.domain C σ hSmooth := by
  have hO : LocallyRankOne O := by
    intro x
    exact ⟨⊤, trivial, ⟨(Scheme.Modules.restrictFunctorIsoPullback
      (⊤ : C.X.Opens).ι).app O ≪≫ pullbackUnitIso (⊤ : C.X.Opens).ι⟩⟩
  obtain ⟨i, _, hp⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth O hO p
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (φ i).open_target ((φ i) p)
    ((φ i).map_source hp)
  exact ⟨⟨i, (φ i) p, r, hr, hB⟩, hp, mem_ball_self hr⟩

/-- Every actual continuous path has a finite monotone subdivision into
subordinate Abel disks, chosen geometrically and independently of a form. -/
theorem exists_abelPathSubdivision {p q : ComplexRationalPoint C σ} (γ : Path p q) :
    ∃ (t : ℕ → Set.Icc (0 : ℝ) 1) (n : ℕ),
      t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ k < n, ∃ D : AbelChartDisk C σ hSmooth,
        MapsTo γ (Icc (t k) (t (k + 1))) (D.domain C σ hSmooth) := by
  let U : AbelChartDisk C σ hSmooth → Set (Set.Icc (0 : ℝ) 1) :=
    fun D => γ ⁻¹' D.domain C σ hSmooth
  have hU (D) : IsOpen (U D) :=
    (AbelChartDisk.isOpen_domain C σ hSmooth D).preimage γ.continuous
  have hcover : univ ⊆ ⋃ D, U D := by
    intro t _
    obtain ⟨D, ht⟩ := exists_abelChartDisk_at C σ hSmooth (γ t)
    exact mem_iUnion.mpr ⟨D, ht⟩
  obtain ⟨t, ht0, hmono, ⟨n, hn⟩, hseg⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hU hcover
  exact ⟨t, n, ht0, hn n le_rfl, hmono, fun k _ => hseg k⟩

end ArithCoh.Archimedean.ThetaFamily
