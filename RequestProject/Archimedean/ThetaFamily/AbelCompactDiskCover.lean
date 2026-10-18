module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDiskCover
public import RequestProject.Archimedean.ComplexFibreCompact
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A finite compact inner-disk cover of the actual curve

Each compact core is the inverse-chart image of a closed inner complex ball,
strictly contained in its outer subordinate Abel disk. The inner open disks
cover by the actual atlas and projective compactness. Thus intersections of
cores remain compact and lie inside both outer disks, as required for later
finite primitive-transition images. No period-generation claim is made here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelCompactDiskPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A genuine compact inner core strictly inside an actual Abel chart disk. -/
structure AbelCompactChartDisk where
  outer : AbelChartDisk C σ hSmooth
  innerRadius : ℝ
  innerPositive : 0 < innerRadius
  inner_lt_outer : innerRadius < outer.radius

def AbelCompactChartDisk.inner (D : AbelCompactChartDisk C σ hSmooth) :
    AbelChartDisk C σ hSmooth where
  chart := D.outer.chart
  center := D.outer.center
  radius := D.innerRadius
  positive := D.innerPositive
  subordinate := fun _ hz => D.outer.subordinate (ball_subset_ball D.inner_lt_outer.le hz)

/-- Literal inverse-chart image of the compact closed inner ball. -/
def AbelCompactChartDisk.core (D : AbelCompactChartDisk C σ hSmooth) :
    Set (ComplexRationalPoint C σ) :=
  (φ D.outer.chart).symm '' closedBall D.outer.center D.innerRadius

theorem AbelCompactChartDisk.core_subset_outer (D : AbelCompactChartDisk C σ hSmooth) :
    D.core C σ hSmooth ⊆ D.outer.domain C σ hSmooth := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := closedBall_subset_ball D.inner_lt_outer hz
  have hzt := D.outer.subordinate hz'
  exact ⟨(φ D.outer.chart).map_target hzt,
    by simpa only [mem_preimage, (φ D.outer.chart).right_inv hzt] using hz'⟩

theorem AbelCompactChartDisk.inner_subset_core (D : AbelCompactChartDisk C σ hSmooth) :
    (D.inner C σ hSmooth).domain C σ hSmooth ⊆ D.core C σ hSmooth := by
  rintro q ⟨hq, hz⟩
  exact ⟨(φ D.outer.chart) q, ball_subset_closedBall hz, (φ D.outer.chart).left_inv hq⟩

theorem AbelCompactChartDisk.isCompact_core (D : AbelCompactChartDisk C σ hSmooth) :
    IsCompact (D.core C σ hSmooth) :=
  (isCompact_closedBall D.outer.center D.innerRadius).image_of_continuousOn
    ((φ D.outer.chart).continuousOn_symm.mono
      (fun _ hz => D.outer.subordinate (closedBall_subset_ball D.inner_lt_outer hz)))

/-- The original unit-frame chart and a strictly smaller radius give a core
whose interior disk contains any prescribed actual curve point. -/
theorem exists_abelCompactChartDisk_at (p : ComplexRationalPoint C σ) :
    ∃ D : AbelCompactChartDisk C σ hSmooth,
      p ∈ (D.inner C σ hSmooth).domain C σ hSmooth := by
  have hO : LocallyRankOne O := by
    intro x
    exact ⟨⊤, trivial, ⟨(Scheme.Modules.restrictFunctorIsoPullback
      (⊤ : C.X.Opens).ι).app O ≪≫ pullbackUnitIso (⊤ : C.X.Opens).ι⟩⟩
  obtain ⟨i, _, hp⟩ := complexFibreLineFrameChart_exists_at C σ hSmooth O hO p
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (φ i).open_target ((φ i) p)
    ((φ i).map_source hp)
  refine ⟨⟨⟨i, (φ i) p, r, hr, hB⟩, r / 2, half_pos hr, half_lt_self hr⟩, hp, ?_⟩
  exact mem_ball_self (half_pos hr)

/-- A finite set of these actual inner open disks covers the whole curve. -/
theorem exists_finite_abelCompactChartDisk_cover :
    ∃ F : Finset (AbelCompactChartDisk C σ hSmooth),
      ∀ p : ComplexRationalPoint C σ, ∃ D ∈ F,
        p ∈ (D.inner C σ hSmooth).domain C σ hSmooth := by
  classical
  have hc : (univ : Set (ComplexRationalPoint C σ)) ⊆
      ⋃ D : AbelCompactChartDisk C σ hSmooth, (D.inner C σ hSmooth).domain C σ hSmooth := by
    intro p _
    obtain ⟨D, hp⟩ := exists_abelCompactChartDisk_at C σ hSmooth p
    exact mem_iUnion.mpr ⟨D, hp⟩
  obtain ⟨F, hF⟩ := (complexRationalPoint_isCompact_univ C σ).elim_finite_subcover
    (fun D : AbelCompactChartDisk C σ hSmooth => (D.inner C σ hSmooth).domain C σ hSmooth)
    (fun D => (D.inner C σ hSmooth).isOpen_domain C σ hSmooth) hc
  refine ⟨F, fun p => ?_⟩
  simpa only [mem_iUnion, exists_prop] using hF (mem_univ p)

end ArithCoh.Archimedean.ThetaFamily
