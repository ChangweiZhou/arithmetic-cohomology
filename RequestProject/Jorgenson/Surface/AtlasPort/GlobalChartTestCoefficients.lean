module

public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestLift
public import RequestProject.Jorgenson.Surface.AtlasPort.OriginalPatchEnergy
public import RequestProject.Archimedean.ChartWirtinger

/-! New original supported-test coefficient adapters, 2026-10-10.
The extension has exactly the input coefficient in its receiving chart,
and its genuine global dbar has exactly the ordinary chart dbar coefficient.
These proofs use the original frame self-transition and representative
independence of the already constructed global dbar. Fresh Lean required. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false



/-- The actual original coefficient of the extension, in every frame. -/
theorem complexFibreOriginalLineCoefficient_globalChartTest
    (j i : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 j u) i z =
        complexFibreChartTestCoefficient 𝔛 j i u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · rw [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · rw [complexFibreOriginalLineCoefficient, dif_neg hz]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z
      (fun h => hz h.1), zero_mul]

/-- The receiving chart recovers the literal compact test, everywhere. -/
theorem complexFibreOriginalLineCoefficient_supportedChartTest_self
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 j u) j z = u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target
  · rw [complexFibreOriginalLineCoefficient_globalChartTest]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_self 𝔛 j z hz, one_mul]
    change u ((complexFibreLineFrameChart 𝔛 j)
      ((complexFibreLineFrameChart 𝔛 j).symm z)) = u z
    rw [(complexFibreLineFrameChart 𝔛 j).right_inv hz]
  · rw [complexFibreOriginalLineCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hz (u.tsupport_subset h))).symm

/-- The actual global dbar of the extension is the chart derivative in the
receiving frame. There is no assumed regularity or derivative identity. -/
theorem complexFibreOriginalLineDbarCoefficient_globalChartTest_self
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 j u) j z =
        chartDbar (complexFibreLineFrameTarget 𝔛 j) u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 j).target
  · have hrep : ∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ j).target},
        u w.val = (complexFibreGlobalChartTestSection 𝔛 j u).val j w := by
      intro w
      have h := complexFibreOriginalLineCoefficient_supportedChartTest_self 𝔛 j u w.val
      rw [complexFibreOriginalLineCoefficient, dif_pos w.property.1] at h
      exact h.symm
    rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
      complexFibreOpenLineDbar_apply_of_representative 𝔛 ⊤
        (complexFibreGlobalChartTestSection 𝔛 j u) j u z hrep ⟨hz, mem_univ _⟩]
    simp [chartDbar_apply, localDbarForm, form01, dbarz, Complex.conjCLE_apply]
  · rw [complexFibreOriginalLineDbarCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun h =>
      hz (u.tsupport_subset (chartDbar_support _ u h)))).symm


/-- Outside the genuine receiving support, the global derivative is zero.
Compact support inside the chart supplies an actual zero neighborhood. -/
theorem complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off
    (j i : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (hj : (complexFibreLineFrameChart 𝔛 i).symm z ∉
      (complexFibreLineFrameChart 𝔛 j).source) :
    complexFibreOriginalLineDbarCoefficient 𝔛
      (complexFibreGlobalChartTestSection 𝔛 j u) i z = 0 := by
  classical
  let φi := complexFibreLineFrameChart 𝔛 i
  let φj := complexFibreLineFrameChart 𝔛 j
  let S := φj.symm '' tsupport u
  have hS : IsCompact S := u.hasCompactSupport.image_of_continuousOn
    (φj.symm.continuousOn.mono u.tsupport_subset)
  have hs : φi.symm z ∉ S := by
    rintro ⟨w, hw, heq⟩
    apply hj
    rw [← heq]
    exact φj.map_target (u.tsupport_subset hw)
  have he : ∀ᶠ w in 𝓝 z, φi.symm w ∉ S :=
    (φi.continuousAt_symm hz) (hS.isClosed.isOpen_compl.mem_nhds hs)
  have ht : ∀ᶠ w in 𝓝 z, w ∈ φi.target := φi.open_target.mem_nhds hz
  have hzero : complexFibreChartTestCoefficient 𝔛 j i u =ᶠ[𝓝 z]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [he, ht] with w hw hwt
    exact complexFibreChartTestCoefficient_zero_off 𝔛 j i u hwt hw
  have hrep : ∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target},
      complexFibreChartTestCoefficient 𝔛 j i u w.val =
        (complexFibreGlobalChartTestSection 𝔛 j u).val i w := fun _ => rfl
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply_of_representative 𝔛 ⊤
      (complexFibreGlobalChartTestSection 𝔛 j u) i
      (complexFibreChartTestCoefficient 𝔛 j i u) z hrep ⟨hz, mem_univ _⟩]
  have hd : fderiv ℝ (complexFibreChartTestCoefficient 𝔛 j i u) z = 0 := by
    rw [hzero.fderiv_eq]
    simp
  simp [localDbarForm, localDbar, hd, form01, dbarz]

end ArithCoh.Archimedean.AtlasPort