module

public import RequestProject.Archimedean.ComplexFibrePartitionEnergy

/-!
# Rellich stated using the original line section and original line dbar

The patch energies below evaluate the actual target-valued section and the
actual global Dolbeault map. Smooth representatives are eliminated from the
statement by proved integral equalities on the constructed compact patches.
The final theorem also constructs its partition and metric from rank one.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance originalPatchEnergyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibreOriginalLineCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    f.val i ⟨z, hz, mem_univ _⟩ else 0

def complexFibreOriginalLineDbarCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    (complexFibreOpenLineDbar C σ hSmooth L ⊤ f).val i ⟨z, hz, mem_univ _⟩ 1 else 0

theorem complexFibreOriginalLineCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreOriginalLineCoefficient C σ hSmooth L f i z =
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i z := by
  classical
  rw [complexFibreOriginalLineCoefficient, dif_pos hz]
  exact ((complexFibreOpenLineZeroRepresentative_spec C σ hSmooth L ⊤ f i).2
    ⟨z, hz, mem_univ _⟩).symm

theorem complexFibreOriginalLineDbarCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i z =
      localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i) z := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply C σ hSmooth L ⊤ f i z ⟨hz, mem_univ _⟩]
  simp [localDbarForm, form01, dbarz, Complex.conjCLE_apply]

def complexFibreOriginalPatchNormSq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) : ℝ :=
  ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
    H.weight i.val z * ‖complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z‖ ^ 2

def complexFibreOriginalPatchDbarNormSq
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) : ℝ :=
  ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
    H.weight i.val z * ‖complexFibreOriginalLineDbarCoefficient C σ hSmooth L f i.val z‖ ^ 2

theorem complexFibreOriginalPatchNormSq_eq_representative
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreOriginalPatchNormSq C σ hSmooth L P H i f =
      ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val z‖ ^ 2 := by
  apply setIntegral_congr_fun
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isClosed.measurableSet
  intro z hz
  dsimp only
  rw [complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L f i.val
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i hz)]

theorem complexFibreOriginalPatchDbarNormSq_eq_representative
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreOriginalPatchDbarNormSq C σ hSmooth L P H i f =
      ∫ z in complexFibrePartitionChartCompact C σ hSmooth L P i,
        H.weight i.val z * ‖localDbar (complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f i.val) z‖ ^ 2 := by
  apply setIntegral_congr_fun
    (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).isClosed.measurableSet
  intro z hz
  dsimp only
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative C σ hSmooth L f i.val
    (complexFibrePartitionChartCompact_subset C σ hSmooth L P i hz)]

set_option maxHeartbeats 800000 in
/-- The compactness statement uses only bounds on the original section and
original global dbar, evaluated in actual constructed patches. -/
theorem complexFibreFiniteL2Coordinates_rellich_of_actual_line_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (S : Set (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))
    (M B : P.frames → ℝ)
    (hnorm : ∀ i f, f ∈ S → complexFibreOriginalPatchNormSq C σ hSmooth L P H i f ≤ M i)
    (henergy : ∀ i f, f ∈ S → complexFibreOriginalPatchDbarNormSq C σ hSmooth L P H i f ≤ B i) :
    IsCompact (closure (complexFibreFiniteL2Coordinates C σ hSmooth L P '' S)) := by
  apply complexFibreFiniteL2Coordinates_rellich_of_original_dbar C σ hSmooth L P H S M B
  · intro i f hf
    rw [← complexFibreOriginalPatchNormSq_eq_representative]
    exact hnorm i f hf
  · intro i f hf
    rw [← complexFibreOriginalPatchDbarNormSq_eq_representative]
    exact henergy i f hf

set_option maxHeartbeats 800000 in
/-- Rank one supplies both the finite partition and positive metric. All
remaining hypotheses are bounds on the actual section family and its dbar. -/
theorem complexFibre_constructedFiniteL2_rellich (hL : LocallyRankOne L)
    (S : Set (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))
    (M B : (complexFibreFiniteFramePartition C σ hSmooth L hL).frames → ℝ)
    (hnorm : ∀ i f, f ∈ S → complexFibreOriginalPatchNormSq C σ hSmooth L
      (complexFibreFiniteFramePartition C σ hSmooth L hL)
      (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) i f ≤ M i)
    (henergy : ∀ i f, f ∈ S → complexFibreOriginalPatchDbarNormSq C σ hSmooth L
      (complexFibreFiniteFramePartition C σ hSmooth L hL)
      (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) i f ≤ B i) :
    IsCompact (closure (complexFibreFiniteL2Coordinates C σ hSmooth L
      (complexFibreFiniteFramePartition C σ hSmooth L hL) '' S)) :=
  complexFibreFiniteL2Coordinates_rellich_of_actual_line_dbar C σ hSmooth L
    (complexFibreFiniteFramePartition C σ hSmooth L hL)
    (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL) S M B hnorm henergy

end ArithCoh.Archimedean
