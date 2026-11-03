module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNConstantHarmonic
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNShiftDefect

set_option autoImplicit false

/-!
# The original geometric exterior DtN kills the true constant mode

The original global constant function produces a smooth REAL harmonic
exterior with exact Haar circle trace e₀. The previously proved original
mixed Green symmetry and zero-normal-mean conservation force its
normal to be identically ZERO by density of the original real trace
domain. No smooth normal-germ regularity or abstract |D| multiplier
is postulated.

We then place the actual (e₀,0) pair in the original and closed
operator graphs and deduce that all weak Robin defects are
orthogonal to the real constant mode.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricConstantDtNTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricConstantDtNHaarInner : InnerProductSpace ℝ HC :=
  InnerProductSpace.complexToReal
local instance geometricConstantDtNBoundaryInner : InnerProductSpace ℝ E :=
  Submodule.innerProductSpace E
local instance geometricConstantDtNBoundaryComplete : CompleteSpace E :=
  realBoundarySubspace_isClosed.completeSpace_coe

/-- The actual constant Fourier class belongs to the true REAL
probability-Haar boundary Hilbert space. -/
def wentworthConstantRealBoundary : E :=
  ⟨mode 0, by
    rw [← roundDiskTrace_one_eq_mode_zero (0 : ℝ)]
    exact roundDiskTrace_mem_realBoundarySubspace
      (fun _ : Plane => (1 : ℝ)) contDiff_const 0⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The original global constant produces a real geometric
boundary-normal pair with the ACTUAL circle constant as its first
coordinate. The second coordinate is not supplied in advance. -/
theorem complexFibreActualExteriorRealDtNRelation_constant_exists
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ n : HC, (mode 0, n) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
  let f := complexFibreSmoothScalarConstant C σ hSmooth (1 : ℂ)
  refine ⟨complexFibreSmoothExteriorScaledNormalAt C σ hSmooth j b hBj f,
    b - 2, b - 1, by linarith, by linarith, f, ?_, ?_, rfl⟩
  · exact complexFibreSmoothScalarConstant_one_mem_harmonicExterior
      C σ hSmooth P A j (b - 1)
  · exact complexFibreSmoothScalarConstant_one_realCircleTrace
      C σ hSmooth j b hBj

/-- Milestone: for the GENUINE original compact-surface real exterior
DtN, the constant Fourier boundary mode has precisely zero normal.
The proof uses original mixed Green reciprocity, zero-normal-mean
Stokes conservation and the dense real boundary domain, not
a postulated geometric zero-mode identity. -/
theorem complexFibreActualExteriorRealDtNRealOperator_constant_graph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (wentworthConstantRealBoundary, (0 : E)) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).graph := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  obtain ⟨n, hn⟩ :=
    complexFibreActualExteriorRealDtNRelation_constant_exists
      C σ hSmooth P A j b hBj
  have hnReal : n ∈ E :=
    (complexFibreActualExteriorRealDtNRelation_components_real
      C σ hSmooth P A j b hBj (mode 0, n) hn).2
  let d : E := ⟨n, hnReal⟩
  have hpair : (wentworthConstantRealBoundary, d) ∈ T.graph := by
    change (wentworthConstantRealBoundary, d) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).graph
    rw [complexFibreActualExteriorRealDtNRealOperator_graph]
    exact hn
  have hdom : wentworthConstantRealBoundary ∈ T.domain :=
    LinearPMap.mem_domain_of_mem_graph hpair
  let e₀ : T.domain := ⟨wentworthConstantRealBoundary, hdom⟩
  have hTe : T e₀ = d :=
    ((LinearPMap.image_iff hdom).mpr hpair).symm
  have hDense : Dense (T.domain : Set E) :=
    complexFibreActualExteriorRealDtNRealOperator_denseDomain
      C σ hSmooth P A j b hBj
  have hAdj : T.IsFormalAdjoint T :=
    complexFibreActualExteriorRealDtNRealOperator_formalSelfAdjoint
      C σ hSmooth P A j b hBj
  have hZeroPair (w : T.domain) :
      inner ℝ wentworthConstantRealBoundary (T w) = 0 := by
    have hz := complexFibreActualExteriorRealDtNRealOperator_normal_mean_zero
      C σ hSmooth P A j b hBj w
    have hc : inner ℂ (mode 0) (((T w : E) : HC)) = 0 := by
      simpa only [coeff, transform, mode, HilbertBasis.repr_apply_apply] using hz
    change (inner ℂ (mode 0) (((T w : E) : HC))).re = 0
    rw [hc]
    rfl
  have hTeZero : T e₀ = 0 := by
    apply hDense.eq_zero_of_inner_left ℝ
    intro w hw
    let w₀ : T.domain := ⟨w, hw⟩
    calc
      inner ℝ (T e₀) w = inner ℝ wentworthConstantRealBoundary (T w₀) :=
        hAdj e₀ w₀
      _ = 0 := hZeroPair w₀
  have hd : d = 0 := hTe.symm.trans hTeZero
  simpa only [hd] using hpair

/-- The genuine constant graph pair remains in the canonical MINIMAL
closed geometric DtN graph. This is not a Friedrichs-extension substitute. -/
theorem complexFibreActualExteriorRealDtNRealOperator_closure_constant_graph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (wentworthConstantRealBoundary, (0 : E)) ∈
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).closure.graph := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hle : T.graph ≤ T.closure.graph :=
    LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
  exact hle (complexFibreActualExteriorRealDtNRealOperator_constant_graph
    C σ hSmooth P A j b hBj)

/-- Every weak Robin defect of the ORIGINAL real geometric exterior
DtN is orthogonal to the genuine constant Fourier boundary class:
the remaining deficiency is entirely in the mean-zero REAL sector. -/
theorem complexFibreActualExteriorRealRobinDefect_orthogonal_constant
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (y : E)
    (hy : complexFibreActualExteriorRealRobinDefect
      C σ hSmooth P A j b hBj y) :
    inner ℝ y wentworthConstantRealBoundary = 0 := by
  have hpair := complexFibreActualExteriorRealDtNRealOperator_constant_graph
    C σ hSmooth P A j b hBj
  have h := hy ⟨(wentworthConstantRealBoundary, (0 : E)), hpair⟩
  change inner ℝ y (wentworthConstantRealBoundary + (0 : E)) = 0 at h
  simpa only [add_zero] using h

end ArithCoh.Archimedean
end
