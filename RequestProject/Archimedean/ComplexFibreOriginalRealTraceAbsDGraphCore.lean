module

public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceDensity
public import RequestProject.Archimedean.WentworthForwardRealGraphCore
public import RequestProject.Archimedean.WentworthRoundDiskSobolevTrace

set_option autoImplicit false

/-!
# Actual smooth scalar boundary witnesses: real H¹ graph core for |D|

The original globally smooth scalar chart-datum construction realizes the
UNWEIGHTED prescribed Fourier coordinate value. This file upgrades the
previous real L² range-density result to a joint value/|D|-image
graph-density theorem for traces of those actual original smooth scalars.

The ambient graph is the genuine two-sided probability-Haar Fourier |D|
graph. We do NOT equate it to the original exterior harmonic DtN graph.
In particular, these smooth scalar witnesses are not asserted harmonic
on the punctured compact surface. A separate exterior harmonic lifting
theorem with joint normal convergence is required for that operator core.

This file is a source-only candidate; no Lean compilation is claimed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean
open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance originalRealTraceAbsDTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual GLOBAL smooth scalar has the exact prescribed UNWEIGHTED
Fourier coordinate value on the original closed chart disk. The
canonical unit coefficient was already cancelled by the real chart
datum construction, not silently inserted into the boundary data. -/
theorem complexFibreOriginalRealFourierScalar_unweighted_on_disk
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b)) :
    (complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n).val
        ((complexFibreLineFrameChart C σ hSmooth O j).symm z) =
      (L (diskMode n (Real.exp b) z) : ℂ) := by
  exact complexFibreSmoothScalarChartDatum_apply
    C σ hSmooth j b hBj
    (complexFibreRealFourierPlaneDatum L n b)
    (complexFibreRealFourierPlaneDatum_contDiff L n b) z hz

/-- Every original globally smooth REAL circle trace lies in the
maximal two-sided |D| domain by genuine C² Cartesian boundary
smoothness. This is a statement about the scalar trace, not its
exterior-harmonic Dirichlet-to-Neumann image. -/
theorem complexFibreOriginalSmoothRealTrace_mem_absDDomain
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f ∈ absDDomain := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  change roundDiskTrace u hu b ∈ absDDomain
  exact roundDiskTrace_mem_absDDomain u hu b

/-- Joint boundary-value/|D|-image pairs of original globally smooth
REAL scalar traces. The second component is the genuine unbounded
Fourier derivative of the first; it is NOT a geometric exterior normal. -/
def complexFibreOriginalSmoothRealTraceAbsDGraphSet
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Set (WentworthCircle.H × WentworthCircle.H) :=
  Set.range (fun f : complexFibreSmoothScalarSubmodule C σ hSmooth =>
    (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f,
     absD ⟨complexFibreSmoothScalarRealCircleTraceAt
       C σ hSmooth j b hBj f,
       complexFibreOriginalSmoothRealTrace_mem_absDDomain
         C σ hSmooth j b hBj f⟩))

/-- Take only finite REAL-linear combinations of actual original
smooth scalar graph pairs; complex scalar closure would be wrong. -/
def complexFibreOriginalSmoothRealTraceAbsDGraphSpan
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ (WentworthCircle.H × WentworthCircle.H) :=
  Submodule.span ℝ
    (complexFibreOriginalSmoothRealTraceAbsDGraphSet
      C σ hSmooth j b hBj)

/-- Either genuinely real Fourier component, whenever its previously
proved |D|-eigenvector formula is supplied, is the graph pair of a
specific original globally smooth scalar (not merely an L² limit). -/
private theorem original_real_fourier_mode_graph_mem_span
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (hDomain : modePartH L n ∈ absDDomain)
    (hEigen : absD ⟨modePartH L n, hDomain⟩ =
      (frequency n : ℂ) • modePartH L n) :
    (modePartH L n, (frequency n : ℂ) • modePartH L n) ∈
      complexFibreOriginalSmoothRealTraceAbsDGraphSpan
        C σ hSmooth j b hBj := by
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  have hTrace :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f = modePartH L n :=
    complexFibreRealFourierSmoothScalar_realCircleTrace_eq
      C σ hSmooth j b hBj L n
  have hSubtype :
      (⟨complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj f,
        complexFibreOriginalSmoothRealTrace_mem_absDDomain
          C σ hSmooth j b hBj f⟩ : absDDomain) =
      ⟨modePartH L n, hDomain⟩ := Subtype.ext hTrace
  apply Submodule.subset_span
  refine ⟨f, ?_⟩
  apply Prod.ext
  · exact hTrace.symm
  · rw [hSubtype]
    exact hEigen.symm

/-- Real cosine and sine Fourier graph generators are both realized
by specific globally smooth ORIGINAL scalar boundary tests. -/
theorem complexFibreOriginalRealFourier_graph_re_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    (modePartH Complex.reCLM n,
      (frequency n : ℂ) • modePartH Complex.reCLM n) ∈
        complexFibreOriginalSmoothRealTraceAbsDGraphSpan
          C σ hSmooth j b hBj :=
  original_real_fourier_mode_graph_mem_span
    C σ hSmooth j b hBj Complex.reCLM n
    (modePartH_re_mem_absDDomain n)
    (absD_modePartH_re n)

theorem complexFibreOriginalRealFourier_graph_im_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℤ) :
    (modePartH Complex.imCLM n,
      (frequency n : ℂ) • modePartH Complex.imCLM n) ∈
        complexFibreOriginalSmoothRealTraceAbsDGraphSpan
          C σ hSmooth j b hBj :=
  original_real_fourier_mode_graph_mem_span
    C σ hSmooth j b hBj Complex.imCLM n
    (modePartH_im_mem_absDDomain n)
    (absD_modePartH_im n)

/-- All finite projected signed Fourier graph pairs are contained in
the finite REAL span of the original globally smooth scalar pairs.
This uses both signs and both real Fourier components. -/
theorem realFourierGraphSpan_le_originalRealScalarGraphSpan
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    realFourierGraphSpan ≤
      complexFibreOriginalSmoothRealTraceAbsDGraphSpan
        C σ hSmooth j b hBj := by
  let S := complexFibreOriginalSmoothRealTraceAbsDGraphSpan
    C σ hSmooth j b hBj
  apply Submodule.span_le.mpr
  rintro p ⟨⟨n, c⟩, rfl⟩
  have hRe :
      (modePartH Complex.reCLM n,
        (frequency n : ℂ) • modePartH Complex.reCLM n) ∈ S :=
    complexFibreOriginalRealFourier_graph_re_mem
      C σ hSmooth j b hBj n
  have hIm :
      (modePartH Complex.imCLM n,
        (frequency n : ℂ) • modePartH Complex.imCLM n) ∈ S :=
    complexFibreOriginalRealFourier_graph_im_mem
      C σ hSmooth j b hBj n
  have hCombined :
      c.re • (modePartH Complex.reCLM n,
          (frequency n : ℂ) • modePartH Complex.reCLM n) -
        c.im • (modePartH Complex.imCLM n,
          (frequency n : ℂ) • modePartH Complex.imCLM n) ∈ S :=
    S.sub_mem (S.smul_mem c.re hRe) (S.smul_mem c.im hIm)
  have hDecompose :
      realFourierGraphPair n c =
        c.re • (modePartH Complex.reCLM n,
          (frequency n : ℂ) • modePartH Complex.reCLM n) -
        c.im • (modePartH Complex.imCLM n,
          (frequency n : ℂ) • modePartH Complex.imCLM n) := by
    apply Prod.ext
    · change realPartH (c • mode n) =
        c.re • modePartH Complex.reCLM n -
          c.im • modePartH Complex.imCLM n
      exact realPartH_smul_mode c n
    · change realPartH (c • ((frequency n : ℂ) • mode n)) =
        c.re • ((frequency n : ℂ) • modePartH Complex.reCLM n) -
          c.im • ((frequency n : ℂ) • modePartH Complex.imCLM n)
      calc
        _ = (frequency n : ℂ) • realPartH (c • mode n) :=
          realPartH_smul_absD_mode c n
        _ = _ := by
          rw [realPartH_smul_mode, smul_sub,
            smul_comm (frequency n : ℂ) c.re,
            smul_comm (frequency n : ℂ) c.im]
  rw [hDecompose]
  exact hCombined

/-- Genuine H¹ graph-norm density of ORIGINAL globally smooth REAL
scalar traces for the universal signed Fourier |D| operator.

This is stronger than L² trace density: both f and |D|f converge
jointly in the true Haar H×H norm. The theorem does not promote the
original harmonic-exterior DtN domain to an H¹ core. -/
theorem complexFibreOriginalSmoothRealScalar_absD_graph_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : absDDomain)
    (hf : f.val ∈ realBoundarySubspace) :
    (f.val, absD f) ∈
      closure (complexFibreOriginalSmoothRealTraceAbsDGraphSpan
        C σ hSmooth j b hBj : Set (WentworthCircle.H × WentworthCircle.H)) := by
  have hIncl :=
    realFourierGraphSpan_le_originalRealScalarGraphSpan
      C σ hSmooth j b hBj
  have hClosure : closure (realFourierGraphSpan :
      Set (WentworthCircle.H × WentworthCircle.H)) ⊆
        closure (complexFibreOriginalSmoothRealTraceAbsDGraphSpan
          C σ hSmooth j b hBj :
          Set (WentworthCircle.H × WentworthCircle.H)) :=
    closure_mono (fun _ h => hIncl h)
  exact hClosure (realFourierGraphSpan_closure_contains_real_absD f hf)

end ArithCoh.Archimedean
end
