module

public import RequestProject.Archimedean.ComplexFibrePartitionCoefficientTest
public import RequestProject.Archimedean.ComplexFibreChartKernelTransport

/-! A genuine compact chart test defines a global smooth line section by
its original frame coefficients. Smoothness at the chart boundary follows
from the compact test support; descent follows from the actual cocycle. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestLiftPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local instance globalChartTestLiftPointHausdorff : T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

def complexFibreChartTestCoefficient
    (j i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) (z : ℂ) : ℂ :=
  complexFibreLineFrameCoefficient C σ hSmooth L i j z *
    u (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z)

theorem complexFibreChartTestCoefficient_zero_off
    (j i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (hs : (complexFibreLineFrameChart C σ hSmooth L i).symm z ∉
      (complexFibreLineFrameChart C σ hSmooth L j).symm '' tsupport u) :
    complexFibreChartTestCoefficient C σ hSmooth L j i u z = 0 := by
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
  by_cases hp : φi.symm z ∈ φj.source
  · have hu : φj (φi.symm z) ∉ tsupport u := by
      intro h
      apply hs
      exact ⟨φj (φi.symm z), h, φj.left_inv hp⟩
    change _ * u (φj (φi.symm z)) = 0
    rw [image_eq_zero_of_notMem_tsupport hu, mul_zero]
  · have ho : z ∉ (φi.symm.trans φj).source := fun h => hp h.2
    rw [complexFibreChartTestCoefficient,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i j z ho, zero_mul]

theorem complexFibreChartTestCoefficient_contDiffOn
    (j i : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    ContDiffOn ℝ ∞ (complexFibreChartTestCoefficient C σ hSmooth L j i u)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  let φi := complexFibreLineFrameChart C σ hSmooth L i
  let φj := complexFibreLineFrameChart C σ hSmooth L j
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
      ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j) z ho).contDiffAt.restrict_scalars ℝ
    have hg : ContDiffAt ℝ ∞ (complexFibreLineFrameCoefficient C σ hSmooth L i j) z :=
      ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j) z ho).contDiffAt.restrict_scalars ℝ
    exact (hg.mul (u.contDiff.contDiffAt.comp z hT)).contDiffWithinAt
  · have he : ∀ᶠ w in 𝓝 z, φi.symm w ∉ S :=
      (φi.continuousAt_symm hz) (hS.isClosed.isOpen_compl.mem_nhds hs)
    have ht : ∀ᶠ w in 𝓝 z, w ∈ φi.target := φi.open_target.mem_nhds hz
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [he, ht] with w hw hwt
    exact complexFibreChartTestCoefficient_zero_off C σ hSmooth L j i u hwt hw

theorem complexFibreChartTestCoefficient_descent
    (j i k : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (z : ℂ) (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source) :
    complexFibreChartTestCoefficient C σ hSmooth L j i u z =
      complexFibreLineFrameCoefficient C σ hSmooth L i k z *
        complexFibreChartTestCoefficient C σ hSmooth L j k u
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L k)) z) := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hpoint : (φ k).symm ((φ k) ((φ i).symm z)) = (φ i).symm z :=
    (φ k).left_inv hz.2
  by_cases hp : (φ i).symm z ∈ (φ j).source
  · change complexFibreLineFrameCoefficient C σ hSmooth L i j z * u ((φ j) ((φ i).symm z)) =
      complexFibreLineFrameCoefficient C σ hSmooth L i k z *
        (complexFibreLineFrameCoefficient C σ hSmooth L k j ((φ k) ((φ i).symm z)) *
          u ((φ j) ((φ k).symm ((φ k) ((φ i).symm z)))))
    rw [hpoint, ← mul_assoc]
    have hcoeff : complexFibreLineFrameCoefficient C σ hSmooth L i k z *
        complexFibreLineFrameCoefficient C σ hSmooth L k j ((φ k) ((φ i).symm z)) =
        complexFibreLineFrameCoefficient C σ hSmooth L i j z :=
      complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L i k j z hz hp
    exact congrArg (fun a : ℂ => a * u ((φ j) ((φ i).symm z))) hcoeff.symm
  · have hij : z ∉ ((φ i).symm.trans (φ j)).source := fun h => hp h.2
    have hkj : (φ k) ((φ i).symm z) ∉ ((φ k).symm.trans (φ j)).source := by
      intro h
      have hmem : (φ k).symm ((φ k) ((φ i).symm z)) ∈ (φ j).source := h.2
      exact hp (hpoint ▸ hmem)
    unfold complexFibreChartTestCoefficient
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i j z hij]
    change (0 : ℂ) * _ = _ *
      (complexFibreLineFrameCoefficient C σ hSmooth L k j ((φ k) ((φ i).symm z)) * _)
    rw [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L k j
      ((φ k) ((φ i).symm z)) hkj, zero_mul, zero_mul, mul_zero]

def complexFibreGlobalChartTestSection
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ) →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ where
  toFun u := ⟨fun i z => complexFibreChartTestCoefficient C σ hSmooth L j i u z.val,
    (by
      intro i
      refine ⟨complexFibreChartTestCoefficient C σ hSmooth L j i u, ?_, fun _ => rfl⟩
      simpa only [complexFibreOpenLineFrameChart_target, Opens.coe_top, preimage_univ, inter_univ] using
        complexFibreChartTestCoefficient_contDiffOn C σ hSmooth L j i u),
    (by
      intro i k z hz
      exact complexFibreChartTestCoefficient_descent C σ hSmooth L j i k u z ⟨hz.1.1, hz.2.1⟩)⟩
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
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ))
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).target}) :
    (complexFibreGlobalChartTestSection C σ hSmooth L j u).val i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z.val *
        u (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z.val) := rfl

theorem complexFibrePartitionCoefficientTest_globalChartTestSection
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ)) (x : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreGlobalChartTestSection C σ hSmooth L j.val u) x =
      complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => u z) 0 x 0 := by
  classical
  let φi := complexFibreLineFrameChart C σ hSmooth L i.val
  let φj := complexFibreLineFrameChart C σ hSmooth L j.val
  by_cases hx : x ∈ (φi.symm.trans φj).source
  · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i _ hx.1,
      complexFibreGlobalChartTestSection_apply,
      complexFibreChartKernelTransport_apply C σ hSmooth L P i j _ 0 x 0 hx]
    simp only [Complex.real_smul]
    ring
  · have hz := complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i.val j.val x hx
    have hr : complexFibreChartKernelTransport C σ hSmooth L P i j (fun _ z _ => u z) 0 x 0 = 0 := by
      change (if x ∈ (φi.symm.trans φj).source then _ else (0 : ℂ)) = 0
      rw [if_neg hx]
    rw [hr]
    by_cases hxi : x ∈ φi.target
    · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i _ hxi,
        complexFibreGlobalChartTestSection_apply, hz, zero_mul, smul_zero]
    · exact complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i _ hxi

end ArithCoh.Archimedean
