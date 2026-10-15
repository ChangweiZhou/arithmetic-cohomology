module

public import RequestProject.Archimedean.ComplexFibreOpenLineDbar

/-!
# Original actual frame transport, without the local Cauchy solver

Declaration-preserving extraction of `complexFibreOpenLineZeroFromFrame`
from `ComplexFibreOpenLineLocalDolbeault`. Its statement and proof bytes are
unchanged. The local topology instance has a core-specific name to retain
the original facade instance without a duplicate declaration.
This module transports a supplied smooth scalar; it asserts no local
solvability, completed domain, Green identity or physical metric choice.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open Set Metric
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance openLineFrameTransportCorePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A scalar function in one actual frame defines a genuine smooth descent
section on any analytic open contained in that frame-chart's physical source.
Its coefficient in frame `j` is literally `g_ji * (u ∘ T_ji)`. -/
def complexFibreOpenLineZeroFromFrame
    (V : ComplexFibreAnalyticOpen C σ) (i : ComplexFibreLineFrameChartIndex C σ L)
    (hV : (V : Set _) ⊆ (complexFibreLineFrameChart C σ hSmooth L i).source)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L V := by
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let ψ := complexFibreOpenLineFrameChart C σ hSmooth L V
  let g := complexFibreLineFrameCoefficient C σ hSmooth L
  let F : ∀ j : ComplexFibreLineFrameChartIndex C σ L, ℂ → ℂ :=
    fun j z => g j i z * u (((φ j).symm.trans (φ i)) z)
  refine ⟨fun j z => F j z.val, ?_, ?_⟩
  · intro j
    refine ⟨F j, ?_, fun _ => rfl⟩
    intro z hz
    have hzji : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz.1, hV hz.2⟩
    have hg : ContDiffAt ℝ ∞ (g j i) z :=
      (((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
        z hzji).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hg.mul (hu.contDiffAt.comp z hT)).contDiffWithinAt
  · intro j k z hz
    have hjk : z ∈ ((φ j).symm.trans (φ k)).source := ⟨hz.1.1, hz.2.1⟩
    have hi : (φ j).symm z ∈ (φ i).source := hV hz.1.2
    have hc := complexFibreLineFrameCoefficient_comp_transport C σ hSmooth L j k i z hjk hi
    change g j i z * u ((φ i) ((φ j).symm z)) =
      g j k z * (g k i ((φ k) ((φ j).symm z)) *
        u ((φ i) ((φ k).symm ((φ k) ((φ j).symm z)))))
    have hinv : (φ k).symm ((φ k) ((φ j).symm z)) = (φ j).symm z :=
      (φ k).left_inv hjk.2
    rw [hinv, ← mul_assoc]
    exact congrArg (fun a : ℂ => a * u ((φ i) ((φ j).symm z))) hc.symm

end ArithCoh.Archimedean
