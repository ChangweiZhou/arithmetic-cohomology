module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTestLift
public import RequestProject.Archimedean.ComplexFibreOriginalPatchEnergy
public import RequestProject.Archimedean.ChartWirtinger

/-! New original supported-test coefficient adapters, 2026-10-10.
The extension has exactly the input coefficient in its receiving chart,
and its genuine global dbar has exactly the ordinary chart dbar coefficient.
These proofs use the original frame self-transition and representative
independence of the already constructed global dbar. Fresh Lean required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestCoefficientsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance globalChartTestCoefficientsPointHausdorff : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

/-- The actual original coefficient of the extension, in every frame. -/
theorem complexFibreOriginalLineCoefficient_globalChartTest
    (j i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) i z =
        complexFibreChartTestCoefficient C σ hSmooth L j i u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · rw [complexFibreOriginalLineCoefficient, dif_neg hz]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i j z
      (fun h => hz h.1), zero_mul]

/-- The receiving chart recovers the literal compact test, everywhere. -/
theorem complexFibreOriginalLineCoefficient_supportedChartTest_self
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) j z = u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target
  · rw [complexFibreOriginalLineCoefficient_globalChartTest]
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_self C σ hSmooth L j z hz, one_mul]
    change u ((complexFibreLineFrameChart C σ hSmooth L j)
      ((complexFibreLineFrameChart C σ hSmooth L j).symm z)) = u z
    rw [(complexFibreLineFrameChart C σ hSmooth L j).right_inv hz]
  · rw [complexFibreOriginalLineCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hz (u.tsupport_subset h))).symm

/-- The actual global dbar of the extension is the chart derivative in the
receiving frame. There is no assumed regularity or derivative identity. -/
theorem complexFibreOriginalLineDbarCoefficient_globalChartTest_self
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) j z =
        chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target
  · have hrep : ∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target},
        u w.val = (complexFibreGlobalChartTestSection C σ hSmooth L j u).val j w := by
      intro w
      have h := complexFibreOriginalLineCoefficient_supportedChartTest_self C σ hSmooth L j u w.val
      rw [complexFibreOriginalLineCoefficient, dif_pos w.property.1] at h
      exact h.symm
    rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
      complexFibreOpenLineDbar_apply_of_representative C σ hSmooth L ⊤
        (complexFibreGlobalChartTestSection C σ hSmooth L j u) j u z hrep ⟨hz, mem_univ _⟩]
    simp [chartDbar_apply, localDbarForm, form01, dbarz, Complex.conjCLE_apply]
  · rw [complexFibreOriginalLineDbarCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun h =>
      hz (u.tsupport_subset (chartDbar_support _ u h)))).symm


/-- Outside the genuine receiving support, the global derivative is zero.
Compact support inside the chart supplies an actual zero neighborhood. -/
theorem complexFibreOriginalLineDbarCoefficient_globalChartTest_zero_off
    (j i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (hj : (complexFibreLineFrameChart C σ hSmooth L i).symm z ∉
      (complexFibreLineFrameChart C σ hSmooth L j).source) :
    complexFibreOriginalLineDbarCoefficient C σ hSmooth L
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) i z = 0 := by
  classical
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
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
  have hzero : complexFibreChartTestCoefficient C σ hSmooth L j i u =ᶠ[𝓝 z]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [he, ht] with w hw hwt
    exact complexFibreChartTestCoefficient_zero_off C σ hSmooth L j i u hwt hw
  have hrep : ∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).target},
      complexFibreChartTestCoefficient C σ hSmooth L j i u w.val =
        (complexFibreGlobalChartTestSection C σ hSmooth L j u).val i w := fun _ => rfl
  rw [complexFibreOriginalLineDbarCoefficient, dif_pos hz,
    complexFibreOpenLineDbar_apply_of_representative C σ hSmooth L ⊤
      (complexFibreGlobalChartTestSection C σ hSmooth L j u) i
      (complexFibreChartTestCoefficient C σ hSmooth L j i u) z hrep ⟨hz, mem_univ _⟩]
  have hd : fderiv ℝ (complexFibreChartTestCoefficient C σ hSmooth L j i u) z = 0 := by
    rw [hzero.fderiv_eq]
    simp
  simp [localDbarForm, localDbar, hd, form01, dbarz]

end ArithCoh.Archimedean
