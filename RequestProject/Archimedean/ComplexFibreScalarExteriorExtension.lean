module

public import RequestProject.Archimedean.ComplexFibreGlobalScalarDolbeault
public import RequestProject.Archimedean.ComplexFibreSmoothPartitions
public import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false

/-! Actual smooth extension from a neighborhood of a closed geometric exterior.
A smooth cutoff is constructed on the original compact Hausdorff manifold;
no extension or gluing equation is supplied as a premise. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Manifold
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance scalarExteriorExtensionTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance scalarExteriorExtensionCharted : ChartedSpace ℂ (ComplexRationalPoint C σ) :=
  complexFibreChartedSpace C σ hSmooth
local instance scalarExteriorExtensionCompact : CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance scalarExteriorExtensionT2 : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-- A real-valued smooth scalar on any open neighborhood of a closed region
has an actual original globally smooth real extension agreeing near that region.
The off-domain values of the supplied total function have no regularity role. -/
theorem exists_complexFibreScalarExteriorExtension
    (f : ComplexRationalPoint C σ → ℂ) (S U : Set (ComplexRationalPoint C σ))
    (hS : IsClosed S) (hU : IsOpen U) (hSU : S ⊆ U)
    (hf : letI := complexFibreChartedSpace C σ hSmooth
      ContMDiffOn (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ f U)
    (hreal : ∀ p ∈ U, (f p).im = 0) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      F.val =ᶠ[𝓝ˢ S] f ∧ (∀ p, (F.val p).im = 0) := by
  letI := complexFibreChartedSpace C σ hSmooth
  letI := complexFibre_isRealSmoothManifold C σ hSmooth
  obtain ⟨χ, hzero, hone, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (modelWithCornersSelf ℝ ℂ) hU.isClosed_compl hS
    (Set.disjoint_left.mpr (fun p hpU hpS => hpU (hSU hpS))) (n := ⊤)
  let G : ComplexRationalPoint C σ → ℂ := fun p => χ p • f p
  have hG : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℂ) ∞ G := by
    intro p
    by_cases hp : p ∈ U
    · exact (χ.contMDiff p).smul ((hf p hp).contMDiffAt (hU.mem_nhds hp))
    · have hz := hzero.filter_mono (nhds_le_nhdsSet hp)
      apply contMDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hz] with q hq
      change G q = 0
      simp only [G, hq, zero_smul]
  refine ⟨⟨G, hG⟩, ?_, ?_⟩
  · filter_upwards [hone] with p hp
    change χ p • f p = f p
    rw [hp, one_smul]
  · intro p
    by_cases hp : p ∈ U
    · change (χ p • f p).im = 0
      simp [Complex.real_smul, hreal p hp]
    · have hz : χ p = 0 := hzero.self_of_nhdsSet p hp
      change (χ p • f p).im = 0
      simp [hz]

end ArithCoh.Archimedean
end
