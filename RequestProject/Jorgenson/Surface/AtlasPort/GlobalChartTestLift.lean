module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionCoefficientTest
public import RequestProject.Jorgenson.Surface.AtlasPort.ChartKernelTransport

/-! A genuine compact chart test defines a global smooth line section by
its original frame coefficients. Smoothness at the chart boundary follows
from the compact test support; descent follows from the actual cocycle. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false



def complexFibreChartTestCoefficient
    (j i : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) (z : ℂ) : ℂ :=
  complexFibreLineFrameCoefficient 𝔛 i j z *
    u (((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z)

theorem complexFibreChartTestCoefficient_zero_off
    (j i : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (hs : (complexFibreLineFrameChart 𝔛 i).symm z ∉
      (complexFibreLineFrameChart 𝔛 j).symm '' tsupport u) :
    complexFibreChartTestCoefficient 𝔛 j i u z = 0 := by
  let φi := complexFibreLineFrameChart 𝔛 i
  let φj := complexFibreLineFrameChart 𝔛 j
  by_cases hp : φi.symm z ∈ φj.source
  · have hu : φj (φi.symm z) ∉ tsupport u := by
      intro h
      apply hs
      exact ⟨φj (φi.symm z), h, φj.left_inv hp⟩
    change _ * u (φj (φi.symm z)) = 0
    rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  · have ho : z ∉ (φi.symm.trans φj).source := fun h => hp h.2
    rw [complexFibreChartTestCoefficient,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z ho, zero_mul]

theorem complexFibreChartTestCoefficient_contDiffOn
    (j i : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ)) :
    ContDiffOn ℝ ∞ (complexFibreChartTestCoefficient 𝔛 j i u)
      (complexFibreLineFrameChart 𝔛 i).target := by
  let φi := complexFibreLineFrameChart 𝔛 i
  let φj := complexFibreLineFrameChart 𝔛 j
  let S := φj.symm '' tsupport u
  have hS : IsCompact S := u.hasCompactSupport.image_of_continuousOn
    (φj.symm.continuousOn.mono u.tsupport_subset)
  intro z hz
  by_cases hs : φi.symm z ∈ S
  · obtain ⟨w, hw, heq⟩ := hs
    have hp : φi.symm z ∈ φj.source := by
      rw [← heq]
      exact φj.map_target (u.tsupport_subset hw)
    have ho : z ∈ (φi.symm.trans φj).source := ⟨hz, hp⟩
    have hT : ContDiffAt ℝ ∞ (fun w => (φi.symm.trans φj) w) z :=
      ((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j) z ho).contDiffAt.restrict_scalars ℝ
    have hg : ContDiffAt ℝ ∞ (complexFibreLineFrameCoefficient 𝔛 i j) z :=
      ((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i j) z ho).contDiffAt.restrict_scalars ℝ
    exact (hg.mul (u.contDiff.contDiffAt.comp z hT)).contDiffWithinAt
  · have he : ∀ᶠ w in 𝓝 z, φi.symm w ∉ S :=
      (φi.continuousAt_symm hz) (hS.isClosed.isOpen_compl.mem_nhds hs)
    have ht : ∀ᶠ w in 𝓝 z, w ∈ φi.target := φi.open_target.mem_nhds hz
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [he, ht] with w hw hwt
    exact complexFibreChartTestCoefficient_zero_off 𝔛 j i u hwt hw

theorem complexFibreChartTestCoefficient_descent
    (j i k : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (z : ℂ) (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 k)).source) :
    complexFibreChartTestCoefficient 𝔛 j i u z =
      complexFibreLineFrameCoefficient 𝔛 i k z *
        complexFibreChartTestCoefficient 𝔛 j k u
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 k)) z) := by
  let φ := complexFibreLineFrameChart 𝔛
  have hpoint : (φ k).symm ((φ k) ((φ i).symm z)) = (φ i).symm z :=
    (φ k).left_inv hz.2
  by_cases hp : (φ i).symm z ∈ (φ j).source
  · change complexFibreLineFrameCoefficient 𝔛 i j z * u ((φ j) ((φ i).symm z)) =
      complexFibreLineFrameCoefficient 𝔛 i k z *
        (complexFibreLineFrameCoefficient 𝔛 k j ((φ k) ((φ i).symm z)) *
          u ((φ j) ((φ k).symm ((φ k) ((φ i).symm z)))))
    rw [hpoint, ← mul_assoc]
    have hcoeff : complexFibreLineFrameCoefficient 𝔛 i k z *
        complexFibreLineFrameCoefficient 𝔛 k j ((φ k) ((φ i).symm z)) =
        complexFibreLineFrameCoefficient 𝔛 i j z :=
      complexFibreLineFrameCoefficient_comp_transport 𝔛 i k j z hz hp
    exact congrArg (fun a : ℂ => a * u ((φ j) ((φ i).symm z))) hcoeff.symm
  · have hij : z ∉ ((φ i).symm.trans (φ j)).source := fun h => hp h.2
    have hkj : (φ k) ((φ i).symm z) ∉ ((φ k).symm.trans (φ j)).source := by
      intro h
      have hmem : (φ k).symm ((φ k) ((φ i).symm z)) ∈ (φ j).source := h.2
      exact hp (hpoint ▸ hmem)
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z hij]
    change (0 : ℂ) * _ = _ *
      (complexFibreLineFrameCoefficient 𝔛 k j ((φ k) ((φ i).symm z)) * _)
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 k j
      ((φ k) ((φ i).symm z)) hkj, zero_mul, zero_mul, mul_zero]

def complexFibreGlobalChartTestSection
    (j : 𝔛.ι) :
    𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ) →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ where
  toFun u := ⟨fun i z => complexFibreChartTestCoefficient 𝔛 j i u z.val,
    (by
      intro i
      refine ⟨complexFibreChartTestCoefficient 𝔛 j i u, ?_, fun _ => rfl⟩
      simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top, preimage_univ, inter_univ] using
        complexFibreChartTestCoefficient_contDiffOn 𝔛 j i u),
    (by
      intro i k z hz
      exact complexFibreChartTestCoefficient_descent 𝔛 j i k u z ⟨hz.1.1, hz.2.1⟩)⟩
  map_add' u v := by
    apply Subtype.ext
    funext i z
    change _ * (u _ + v _) = _ * u _ + _ * v _
    exact mul_add _ _ _
  map_smul' a u := by
    apply Subtype.ext
    funext i z
    change _ * (a * u _) = a * (_ * u _)
    ring

@[simp] theorem complexFibreGlobalChartTestSection_apply
    (j : 𝔛.ι)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j, ℂ))
    (i : 𝔛.ι)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart 𝔛 ⊤ i).target}) :
    (complexFibreGlobalChartTestSection 𝔛 j u).val i z =
      complexFibreLineFrameCoefficient 𝔛 i j z.val *
        u (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z.val) := rfl

theorem complexFibrePartitionCoefficientTest_globalChartTestSection
    (P : ComplexFibreFiniteFramePartition 𝔛) (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℂ)) (x : ℂ) :
    complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreGlobalChartTestSection 𝔛 j.val u) x =
      complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => u z) 0 x 0 := by
  classical
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  by_cases hx : x ∈ (φi.symm.trans φj).source
  · rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i _ hx.1,
      complexFibreGlobalChartTestSection_apply,
      complexFibreChartKernelTransport_apply 𝔛 P i j _ 0 x 0 hx]
    simp only [Complex.real_smul]
    ring
  · have hz := complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i.val j.val x hx
    have hr : complexFibreChartKernelTransport 𝔛 P i j (fun _ z _ => u z) 0 x 0 = 0 := by
      change (if x ∈ (φi.symm.trans φj).source then _ else (0 : ℂ)) = 0
      rw [if_neg hx]
    rw [hr]
    by_cases hxi : x ∈ φi.target
    · rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i _ hxi,
        complexFibreGlobalChartTestSection_apply, hz, zero_mul, smul_zero]
    · exact complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i _ hxi

end ArithCoh.Archimedean.AtlasPort