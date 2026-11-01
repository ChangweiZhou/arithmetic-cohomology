module

public import RequestProject.Jorgenson.Surface.AtlasIndependenceRestrict
public import RequestProject.Jorgenson.Surface.AtlasPlumbing
public import RequestProject.Jorgenson.Surface.SurfacePaperJ

/-!
# Atlas independence for scalar atlases, and the plumbing fibre

**Scalar atlases** (`scalar_spectralInvariants_of_union`). Two covering chart families `c₁`, `c₂`
on a compact Hausdorff `M` whose union `Sum.elim c₁ c₂` is still holomorphically compatible,
carrying conformal metrics `A₁`, `A₂` which are the restrictions (on chart targets) of one
conformal metric `A` on the union, give the same ζ-determinant, `ζ(0)`, Weyl volume, number of
zero modes, `log det (4Δ)` and structure constant — for *any* partitions `P₁`, `P₂`. The proof
writes both scalar line atlases as sub-atlases (`restrictAtlas`, definitionally) of the union
scalar atlas and applies `spectralInvariants_of_common_atlas`.

**Plumbing fibre.** Codex's two finite atlases of `Fiber B τ` — the metric atlas
`finitePlumbingAtlas` (used by `plumbingZetaDeterminant`) and the differential atlas
`plumbingDifferentialAtlas` (used by `plumbingPaperJ`) — together with the grafted metric read in
both (`finitePlumbingMetric` by reindexing, `plumbingSpinAtlasMetric` by recharting) are of this
form: the union is compatible (all charts lie in the maximal atlas of the fibre), and the grafted
metric recharted to the union restricts to both. Hence
* `plumbingZetaDeterminant_eq_surfaceScalar`: `plumbingZetaDeterminant` equals the scalar
  determinant inside `plumbingPaperJ`;
* `plumbing_surfaceStructureConst_eq`: the O-part `surfaceStructureConst` of `plumbingPaperJ` is
  the paper structure constant of the `AtlasPlumbing` data;
* `plumbingPaperJ_eq_finiteAtlas`: `plumbingPaperJ` rewritten with the `AtlasPlumbing` O-data.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff Manifold
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Plumbing

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

section Scalar

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] {ι₁ ι₂ : Type}
  {c₁ : ι₁ → OpenPartialHomeomorph M ℂ} {c₂ : ι₂ → OpenPartialHomeomorph M ℂ}

/-- The scalar atlas of the union of two chart families. -/
abbrev unionScalarAtlas (A : AtlasMetric (Sum.elim c₁ c₂)) : LineAtlas M :=
  scalarLineAtlas (Sum.elim c₁ c₂) A.cover A.holomorphic

/-- The scalar atlas of `c₁` is (definitionally) the sub-atlas `Sum.inl` of the union. -/
theorem scalarLineAtlas_eq_restrict_inl (A : AtlasMetric (Sum.elim c₁ c₂))
    (hcov₁ : ∀ p : M, ∃ i, p ∈ (c₁ i).source) (hholo₁ : ∀ i j, transition c₁ i j ∈ complexGroupoid) :
    scalarLineAtlas c₁ hcov₁ hholo₁ = restrictAtlas (unionScalarAtlas A) Sum.inl hcov₁ := rfl

theorem scalarLineAtlas_eq_restrict_inr (A : AtlasMetric (Sum.elim c₁ c₂))
    (hcov₂ : ∀ p : M, ∃ i, p ∈ (c₂ i).source) (hholo₂ : ∀ i j, transition c₂ i j ∈ complexGroupoid) :
    scalarLineAtlas c₂ hcov₂ hholo₂ = restrictAtlas (unionScalarAtlas A) Sum.inr hcov₂ := rfl

variable (A₁ : AtlasMetric c₁) (A₂ : AtlasMetric c₂) (A : AtlasMetric (Sum.elim c₁ c₂))
  (h₁ : ∀ i z, z ∈ (c₁ i).target → A.weight (Sum.inl i) z = A₁.weight i z)
  (h₂ : ∀ i z, z ∈ (c₂ i).target → A.weight (Sum.inr i) z = A₂.weight i z)

/-- The common-atlas data of two scalar metrics restricting one metric on the union. -/
def scalarCommonAtlasData :
    CommonAtlasData (𝔛 := unionScalarAtlas A) Sum.inl Sum.inr A₁.cover A₂.cover
      (atlasMetricAreaDensity A₁) (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic)
      (atlasMetricAreaDensity A₂) (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic) where
  partition := scalarFramePartition (Sum.elim c₁ c₂) A.cover A.holomorphic
  area := atlasMetricAreaDensity A
  metric := scalarUnitLineMetric (Sum.elim c₁ c₂) A.cover A.holomorphic
  area₁ i z hz := h₁ i z hz
  metric₁ _ _ _ := rfl
  area₂ i z hz := h₂ i z hz
  metric₂ _ _ _ := rfl

include h₁ h₂ in
/-- **Scalar atlas independence.** -/
theorem scalar_spectralInvariants_of_union
    (P₁ : ComplexFibreFiniteFramePartition (scalarLineAtlas c₁ A₁.cover A₁.holomorphic))
    (P₂ : ComplexFibreFiniteFramePartition (scalarLineAtlas c₂ A₂.cover A₂.holomorphic)) :
    complexFibreIntegratedZetaDeterminant _ P₁ (atlasMetricAreaDensity A₁)
          (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic) =
        complexFibreIntegratedZetaDeterminant _ P₂ (atlasMetricAreaDensity A₂)
          (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic) ∧
      Lemma62Surface.zetaZero _ P₁ (atlasMetricAreaDensity A₁)
          (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic) =
        Lemma62Surface.zetaZero _ P₂ (atlasMetricAreaDensity A₂)
          (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic) ∧
      Lemma62Surface.vol _ P₁ (atlasMetricAreaDensity A₁) =
        Lemma62Surface.vol _ P₂ (atlasMetricAreaDensity A₂) ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue _ P₁ (atlasMetricAreaDensity A₁)
            (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic))) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue _ P₂ (atlasMetricAreaDensity A₂)
            (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic))) ∧
      PaperJ.paperLogDet _ P₁ (atlasMetricAreaDensity A₁)
          (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic) =
        PaperJ.paperLogDet _ P₂ (atlasMetricAreaDensity A₂)
          (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic) ∧
      PaperJ.paperStructureConst _ P₁ (atlasMetricAreaDensity A₁)
          (scalarUnitLineMetric c₁ A₁.cover A₁.holomorphic) =
        PaperJ.paperStructureConst _ P₂ (atlasMetricAreaDensity A₂)
          (scalarUnitLineMetric c₂ A₂.cover A₂.holomorphic) :=
  spectralInvariants_of_common_atlas (𝔛 := unionScalarAtlas A) (e₁ := Sum.inl) (e₂ := Sum.inr)
    (hc₁ := A₁.cover) (hc₂ := A₂.cover) P₁ P₂ (scalarCommonAtlasData A₁ A₂ A h₁ h₂)

end Scalar

/-! ### The plumbing fibre -/

section Plumbing

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))

/-- The union of the metric finite atlas and the differential atlas of the plumbing fibre. -/
abbrev plumbingUnionChart : (S.ι ⊕ Unit) ⊕ (S.ι ⊕ Unit) → OpenPartialHomeomorph (Fiber B τ) ℂ :=
  Sum.elim (finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart (differentialChart B τ S)

include hcharts hfirst hsecond in
/-- Every chart involved is in the maximal atlas of the fibre, so the grafted metric charts
together with the union are compatible. -/
theorem plumbing_union_mixed_holomorphic (i j : (BaseMetricIndex X ⊕ Unit) ⊕
    ((S.ι ⊕ Unit) ⊕ (S.ι ⊕ Unit))) :
    transition (Sum.elim (metricChart B τ) (plumbingUnionChart B τ S hcharts hfirst hsecond)) i j ∈
      complexGroupoid := by
  letI := fiberChartedSpace B τ
  letI := fiber_isManifold B τ hfirst hsecond
  have hn : (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).lift_openEmbedding
      (neck_openEmbedding B τ) ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    apply complexGroupoid.subset_maximalAtlas
    exact Set.mem_range_self (Sum.inr ())
  have hm (i : BaseMetricIndex X ⊕ Unit) :
      metricChart B τ i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i =>
      exact ArithCoh.Jorgenson.Degeneration.OpenGluing.lifted_subtype_mem_maximalAtlas complexGroupoid (metricExterior_subset B)
        B.metricExterior_nonempty B.exterior_nonempty (exterior_openEmbedding B τ) i.val
        (lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond i.val i.property)
    | inr i => exact hn
  have hs (i : S.ι ⊕ Unit) :
      differentialChart B τ S i ∈ complexGroupoid.maximalAtlas (Fiber B τ) := by
    cases i with
    | inl i => exact lifted_base_chart_mem_maximalAtlas B τ hfirst hsecond (S.chart i) (hcharts i)
    | inr i => exact hn
  have hall (i : (BaseMetricIndex X ⊕ Unit) ⊕ ((S.ι ⊕ Unit) ⊕ (S.ι ⊕ Unit))) :
      Sum.elim (metricChart B τ) (plumbingUnionChart B τ S hcharts hfirst hsecond) i ∈
        complexGroupoid.maximalAtlas (Fiber B τ) := by
    rcases i with i | i | i
    · exact hm i
    · exact hm (finiteMetricIndex S hcharts i)
    · exact hs i
  exact complexGroupoid.compatible_of_mem_maximalAtlas (hall i) (hall j)

/-- The grafted metric read in the union atlas. -/
def plumbingUnionMetric : AtlasMetric (plumbingUnionChart B τ S hcharts hfirst hsecond) :=
  (graftedMetric B τ hfirst hsecond A).rechart (plumbingUnionChart B τ S hcharts hfirst hsecond)
    (plumbing_union_mixed_holomorphic B τ S hcharts hfirst hsecond)
    (fun p => let ⟨i, hi⟩ := finitePlumbing_cover B τ S hcharts p; ⟨Sum.inl i, hi⟩)

theorem plumbingUnionMetric_inl (i : S.ι ⊕ Unit) (z : ℂ)
    (hz : z ∈ ((finitePlumbingAtlas B τ S hcharts hfirst hsecond).chart i).target) :
    (plumbingUnionMetric B τ S hcharts hfirst hsecond A).weight (Sum.inl i) z =
      (plumbingMetric B τ S hcharts hfirst hsecond A).weight i z := by
  let ec := metricChart B τ (finiteMetricIndex S hcharts i)
  have hz' : z ∈ ec.target := hz
  have h := (graftedMetric B τ hfirst hsecond A).readWeight_eq
    (plumbingUnionChart B τ S hcharts hfirst hsecond)
    (plumbing_union_mixed_holomorphic B τ S hcharts hfirst hsecond) (Sum.inl i) hz
    (finiteMetricIndex S hcharts i) (ec.map_target hz')
  have hd : deriv (transition (Sum.elim (metricChart B τ)
      (plumbingUnionChart B τ S hcharts hfirst hsecond)) (.inr (.inl i))
        (.inl (finiteMetricIndex S hcharts i))) z = 1 :=
    transition_deriv_self (fun _ : Unit => ec) () hz'
  have hv : metricChart B τ (finiteMetricIndex S hcharts i)
      (((plumbingUnionChart B τ S hcharts hfirst hsecond) (Sum.inl i)).symm z) = z :=
    ec.right_inv hz'
  rw [hd, Complex.normSq_one, one_mul, hv] at h
  exact h

theorem plumbingUnionMetric_inr (i : S.ι ⊕ Unit) (z : ℂ) :
    (plumbingUnionMetric B τ S hcharts hfirst hsecond A).weight (Sum.inr i) z =
      (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A).weight i z := rfl

open PaperJ

/-- The scalar data of `plumbingPaperJ`'s O-part. -/
abbrev plumbingSurfaceAtlas : ArithCoh.Jorgenson.Surface.FiniteHolAtlas (Fiber B τ) :=
  plumbingDifferentialAtlas B τ S hcharts hfirst hsecond

/-- **All spectral invariants of the AtlasPort plumbing data equal those of the O-data of
`plumbingPaperJ`.** -/
theorem plumbing_spectralInvariants_eq_surfaceScalar :
    complexFibreIntegratedZetaDeterminant (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
        complexFibreIntegratedZetaDeterminant
          (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
            (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A))
          (surfaceScalarMetric (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)) ∧
      Lemma62Surface.zetaZero (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
        Lemma62Surface.zetaZero
          (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
            (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A))
          (surfaceScalarMetric (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)) ∧
      Lemma62Surface.vol (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A) =
        Lemma62Surface.vol
          (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
            (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A)) ∧
      Nat.card (HeatZetaBridge.ZeroIndex
          (plumbingEigenvalue B τ S hcharts hfirst hsecond A)) =
        Nat.card (HeatZetaBridge.ZeroIndex
          (complexFibreIntegratedResolventBasisLaplacianEigenvalue
            (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
            (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
            (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
              (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A))
            (surfaceScalarMetric (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)))) ∧
      paperLogDet (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
        paperLogDet
          (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
          (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
            (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A))
          (surfaceScalarMetric (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)) ∧
      paperStructureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
          (plumbingPartition B τ S hcharts hfirst hsecond A)
          (plumbingArea B τ S hcharts hfirst hsecond A)
          (plumbingUnitMetric B τ S hcharts hfirst hsecond A) =
        surfaceStructureConst (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
          (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) :=
  scalar_spectralInvariants_of_union (plumbingMetric B τ S hcharts hfirst hsecond A)
    (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A)
    (plumbingUnionMetric B τ S hcharts hfirst hsecond A)
    (plumbingUnionMetric_inl B τ S hcharts hfirst hsecond A)
    (fun i z _ => plumbingUnionMetric_inr B τ S hcharts hfirst hsecond A i z)
    (plumbingPartition B τ S hcharts hfirst hsecond A)
    (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))

/-- **`plumbingZetaDeterminant` is the scalar determinant used inside `plumbingPaperJ`**: the
same grafted metric on two different finite atlases of the fibre. -/
theorem plumbingZetaDeterminant_eq_surfaceScalar :
    plumbingZetaDeterminant B τ S hcharts hfirst hsecond A =
      complexFibreIntegratedZetaDeterminant
        (surfaceScalarAtlas (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
        (surfaceScalarPartition (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond))
        (surfaceScalarArea (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
          (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A))
        (surfaceScalarMetric (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)) :=
  (plumbing_spectralInvariants_eq_surfaceScalar B τ S hcharts hfirst hsecond A).1

/-- The O-part of `plumbingPaperJ` is the paper structure constant of the `AtlasPlumbing` data. -/
theorem plumbing_surfaceStructureConst_eq :
    surfaceStructureConst (plumbingSurfaceAtlas B τ S hcharts hfirst hsecond)
        (plumbingSpinAtlasMetric B τ S hcharts hfirst hsecond A) =
      paperStructureConst (plumbingLineAtlas B τ S hcharts hfirst hsecond A)
        (plumbingPartition B τ S hcharts hfirst hsecond A)
        (plumbingArea B τ S hcharts hfirst hsecond A)
        (plumbingUnitMetric B τ S hcharts hfirst hsecond A) :=
  (plumbing_spectralInvariants_eq_surfaceScalar B τ S hcharts hfirst hsecond A).2.2.2.2.2.symm

end Plumbing

section PlumbingPaperJ

open PaperJ ArithCoh.Jorgenson.Theta

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : ArithCoh.Jorgenson.Surface.FiniteHolAtlas X)
  (P : ArithCoh.Jorgenson.Degeneration.SpinGeometry.SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ι : Type*} [Fintype ι] [DecidableEq ι] (Ω : Matrix ι ι ℂ) (α β : ι → ℝ)

/-- **`plumbingPaperJ` with its O-part computed by the `AtlasPlumbing` determinant data**
(`plumbingLineAtlas`, `plumbingPartition`, `plumbingArea`, `plumbingUnitMetric` on
`finitePlumbingAtlas`). -/
theorem plumbingPaperJ_eq_finiteAtlas :
    plumbingPaperJ B τ S P e₁ e₂ he₁ he₂ hcharts A Ω α β =
      4 * (plumbingSpinPaperLogDet B τ S P e₁ e₂ he₁ he₂ hcharts A +
        paperStructureConst
            (plumbingLineAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
            (plumbingPartition B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
            (plumbingArea B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A)
            (plumbingUnitMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A) / 2 -
        Real.log (thetaCharNormSq Ω α β)) := by
  rw [plumbingPaperJ_eq, plumbing_surfaceStructureConst_eq]

end PlumbingPaperJ

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
