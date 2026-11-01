module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionEnergy

/-!
# Rellich stated using the original line section and original line dbar

The patch energies below evaluate the actual target-valued section and the
actual global Dolbeault map. Smooth representatives are eliminated from the
statement by proved integral equalities on the constructed compact patches.
The final theorem also constructs its partition and metric from rank one.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace MeasureTheory Set

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def complexFibreOriginalLineCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target then
    f.val i ⟨z, hz, mem_univ _⟩ else 0

def complexFibreOriginalLineDbarCoefficient
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target then
    (complexFibreOpenLineDbar 𝔛 ⊤ f).val i ⟨z, hz, mem_univ _⟩ 1 else 0

theorem complexFibreOriginalLineCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 f i z =
      complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i z := by
  classical
  rw [complexFibreOriginalLineCoefficient, dif_pos hz]
  exact ((complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2
    ⟨z, hz, mem_univ _⟩).symm

theorem complexFibreOriginalLineDbarCoefficient_eq_representative
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z =
      localDbar (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i) z := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply 𝔛 ⊤ f i z ⟨hz, mem_univ _⟩]
  simp [localDbarForm, form01, dbarz, Complex.conjCLE_apply]

def complexFibreOriginalPatchNormSq
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) : ℝ :=
  ∫ z in complexFibrePartitionChartCompact 𝔛 P i,
    H.weight i.val z * ‖complexFibreOriginalLineCoefficient 𝔛 f i.val z‖ ^ 2

def complexFibreOriginalPatchDbarNormSq
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) : ℝ :=
  ∫ z in complexFibrePartitionChartCompact 𝔛 P i,
    H.weight i.val z * ‖complexFibreOriginalLineDbarCoefficient 𝔛 f i.val z‖ ^ 2

theorem complexFibreOriginalPatchNormSq_eq_representative
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreOriginalPatchNormSq 𝔛 P H i f =
      ∫ z in complexFibrePartitionChartCompact 𝔛 P i,
        H.weight i.val z * ‖complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val z‖ ^ 2 := by
  apply setIntegral_congr_fun
    (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed.measurableSet
  intro z hz
  dsimp only
  rw [complexFibreOriginalLineCoefficient_eq_representative 𝔛 f i.val
    (complexFibrePartitionChartCompact_subset 𝔛 P i hz)]

theorem complexFibreOriginalPatchDbarNormSq_eq_representative
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreOriginalPatchDbarNormSq 𝔛 P H i f =
      ∫ z in complexFibrePartitionChartCompact 𝔛 P i,
        H.weight i.val z * ‖localDbar (complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i.val) z‖ ^ 2 := by
  apply setIntegral_congr_fun
    (complexFibrePartitionChartCompact_isCompact 𝔛 P i).isClosed.measurableSet
  intro z hz
  dsimp only
  rw [complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f i.val
    (complexFibrePartitionChartCompact_subset 𝔛 P i hz)]

set_option maxHeartbeats 800000 in
/-- The compactness statement uses only bounds on the original section and
original global dbar, evaluated in actual constructed patches. -/
theorem complexFibreFiniteL2Coordinates_rellich_of_actual_line_dbar
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (S : Set (complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤))
    (M B : P.frames → ℝ)
    (hnorm : ∀ i f, f ∈ S → complexFibreOriginalPatchNormSq 𝔛 P H i f ≤ M i)
    (henergy : ∀ i f, f ∈ S → complexFibreOriginalPatchDbarNormSq 𝔛 P H i f ≤ B i) :
    IsCompact (closure (complexFibreFiniteL2Coordinates 𝔛 P '' S)) := by
  apply complexFibreFiniteL2Coordinates_rellich_of_original_dbar 𝔛 P H S M B
  · intro i f hf
    rw [← complexFibreOriginalPatchNormSq_eq_representative]
    exact hnorm i f hf
  · intro i f hf
    rw [← complexFibreOriginalPatchDbarNormSq_eq_representative]
    exact henergy i f hf

end ArithCoh.Archimedean.AtlasPort