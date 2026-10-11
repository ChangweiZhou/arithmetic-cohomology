module

public import RequestProject.Archimedean.ComplexFibreScalarAreaL2Density
public import RequestProject.Archimedean.ComplexFibreScalarDirichletRegularity
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Genuine real smooth cutoffs on the original compact complex fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Filter
open ArithCoh.Curves
open scoped Topology ContDiff Manifold
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance smoothExteriorCutoffTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A compact subset of any original open region has a real-valued original
smooth cutoff equal to one near that compact set and supported inside the region. -/
theorem exists_complexFibreSmoothScalar_cutoff
    (Ω : ComplexFibreAnalyticOpen C σ) (S : Set (ComplexRationalPoint C σ))
    (hS : IsCompact S) (hSΩ : S ⊆ Ω) :
    ∃ χ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      tsupport χ.val ⊆ Ω ∧ (∀ᶠ p in 𝓝ˢ S, χ.val p = 1) ∧
        (∀ p, (χ.val p).im = 0 ∧ (χ.val p).re ∈ Icc (0 : ℝ) 1) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  letI := complexRationalPoint_compactSpace C σ
  letI := complexRationalPoint_t2Space C σ
  letI := Manifold.metrizableSpace (modelWithCornersSelf ℝ ℂ) (ComplexRationalPoint C σ)
  obtain ⟨T, hT, hST, hTΩ⟩ := exists_compact_between hS Ω.isOpen hSΩ
  obtain ⟨f, hf1, hf0, hf⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, ℂ)) hS.isClosed hST
      (n := (⊤ : ℕ∞))
  let χ : complexFibreSmoothScalarSubmodule C σ hSmooth := ⟨fun p => (f p : ℂ), by
    intro p
    exact Complex.ofRealCLM.contDiff.contDiffAt.contMDiffAt.comp p (f.contMDiff p)⟩
  have hsupp : tsupport χ.val ⊆ T := by
    apply closure_minimal _ hT.isClosed
    intro p hp
    by_contra hpt
    apply Function.mem_support.mp hp
    change (f p : ℂ) = 0
    rw [hf0 p hpt, Complex.ofReal_zero]
  refine ⟨χ, hsupp.trans hTΩ, ?_, ?_⟩
  · filter_upwards [hf1] with p hp
    change (f p : ℂ) = 1
    rw [hp, Complex.ofReal_one]
  · intro p
    change (f p : ℂ).im = 0 ∧ (f p : ℂ).re ∈ Icc (0 : ℝ) 1
    exact ⟨Complex.ofReal_im _, hf p⟩

/-- Strictly nested genuine coordinate disks separate the larger closed
exterior from the closure of the smaller constrained disk. -/
theorem complexFibreScalarDirichlet_closedExterior_subset
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
      Metric.ball (0 : ℂ) (Real.exp b))ᶜ ⊆
        complexFibreScalarDirichletExteriorOpen C σ hSmooth j a := by
  letI := complexRationalPoint_t2Space C σ
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j
  have ha : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab.le)).trans hBj
  have hcompact : IsCompact (φ.symm '' Metric.closedBall (0 : ℂ) (Real.exp a)) :=
    (isCompact_closedBall (0 : ℂ) (Real.exp a)).image_of_continuousOn
      (φ.continuousOn_symm.mono ha)
  have hclosure : closure (φ.symm '' Metric.ball (0 : ℂ) (Real.exp a)) ⊆
      φ.symm '' Metric.closedBall (0 : ℂ) (Real.exp a) :=
    closure_minimal (image_mono Metric.ball_subset_closedBall) hcompact.isClosed
  change (φ.symm '' Metric.ball (0 : ℂ) (Real.exp b))ᶜ ⊆
    (closure (φ.symm '' Metric.ball (0 : ℂ) (Real.exp a)))ᶜ
  exact compl_subset_compl.mpr (hclosure.trans
    (image_mono (Metric.closedBall_subset_ball (Real.exp_lt_exp.mpr hab))))

/-- The exterior smoothing cutoff is actually constructed: it is one on a
neighborhood of the entire larger closed exterior and vanishes near the smaller disk. -/
theorem exists_complexFibreSmoothScalar_exteriorCutoff
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target) :
    ∃ χ : complexFibreSmoothScalarSubmodule C σ hSmooth,
      tsupport χ.val ⊆ complexFibreScalarDirichletExteriorOpen C σ hSmooth j a ∧
      (∀ᶠ p in 𝓝ˢ ((complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) j).symm ''
          Metric.ball (0 : ℂ) (Real.exp b))ᶜ, χ.val p = 1) ∧
      (∀ p, (χ.val p).im = 0 ∧ (χ.val p).re ∈ Icc (0 : ℝ) 1) := by
  letI := complexRationalPoint_compactSpace C σ
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j
  have hopen : IsOpen (φ.symm '' Metric.ball (0 : ℂ) (Real.exp b)) :=
    φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hBj)
  exact exists_complexFibreSmoothScalar_cutoff C σ hSmooth
    (complexFibreScalarDirichletExteriorOpen C σ hSmooth j a) _
    hopen.isClosed_compl.isCompact
    (complexFibreScalarDirichlet_closedExterior_subset C σ hSmooth j a b hab hBj)

end ArithCoh.Archimedean
end
