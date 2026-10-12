module

public import RequestProject.Archimedean.ComplexFibreLineMetricScalingSectionUnitary
public import RequestProject.Archimedean.ComplexFibreLineMetricScalingFormUnitary
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarOperator
public import Mathlib.Topology.Algebra.Module.Equiv

/-! Transport of the actual original closed dbar graph under H ↦ d H.

Both normalized Hilbert unitaries act on original smooth representatives by
the same constant (sqrt d)⁻¹. Linearity of the original smooth differential
therefore proves its intertwining. The product of the two actual completed
unitaries maps the literal smooth graph onto the new smooth graph, hence
maps its topological closure onto the new original closed graph.

No graph, domain, adjoint, Laplacian or spectral comparison is supplied as a
hypothesis. This first producer stops at the closed-operator graph identity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricScalingGraphPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A Hd
local notation "F0" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "F1" => ComplexFibreFormL2 C σ hSmooth L P Hd
local notation "G0" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H
local notation "G1" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A Hd
local notation "U" => complexFibreLineL2LineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "V" => complexFibreFormL2LineMetricScaleUnitary C σ hSmooth L P H d hd
local notation "u" => complexFibreLineEnergySectionLineMetricScaleUnitary C σ hSmooth L P A H d hd
local notation "e" => complexFibreLineEnergySectionLineMetricScaleEquiv C σ hSmooth L P A H d hd
local notation "s0" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H
local notation "s1" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A Hd
local notation "j0" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "j1" => complexFibreLineL2Embedding C σ hSmooth L P A Hd
local notation "D0" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A
local notation "D1" => complexFibreLineL2SmoothDbar C σ hSmooth L P Hd A
local notation "g0" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H
local notation "g1" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A Hd
local notation "B0" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "B1" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A Hd
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A Hd
local notation "alpha" => (Real.sqrt d : ℂ)⁻¹

/-- The actual smooth dbar commutes with the two normalized maps because
their actions on the original section and form are the same scalar. -/
theorem complexFibreLineL2SmoothDbar_lineMetricScaleUnitary
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    D1 (u f) = V (D0 f) := by
  have hs : s1 (u f) = alpha • s0 f := by
    rw [complexFibreLineEnergySectionLineMetricScaleUnitary_apply, map_smul,
      complexFibreLineEnergySectionLineMetricScaleEquiv_coefficient]
  change complexFibreSmoothFormToL2 C σ hSmooth L P Hd
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ (s1 (u f))) =
    V (complexFibreSmoothFormToL2 C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤ (s0 f)))
  rw [hs, map_smul, map_smul, complexFibreFormL2LineMetricScaleUnitary_onOriginal]

/-- Product transport on the original Hilbert graph ambients. -/
def complexFibreLineMetricScaleGraphEquiv : G0 ≃L[ℂ] G1 :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ E0 F0).trans
    ((U).toContinuousLinearEquiv.prodCongr (V).toContinuousLinearEquiv)).trans
      (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F1).symm

local notation "W" => complexFibreLineMetricScaleGraphEquiv C σ hSmooth L P A H d hd

theorem complexFibreLineMetricScaleGraphEquiv_apply (x : E0) (y : F0) :
    (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F1)
      (W (WithLp.toLp 2 (x, y))) = (U x, V y) := rfl

/-- The literal smooth graph is carried to the literal new smooth graph. -/
theorem complexFibreLineMetricScaleGraphEquiv_ofSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    W (g0 f) = g1 (u f) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F1).injective
  change (U (j0 f), V (D0 f)) = (j1 (u f), D1 (u f))
  apply Prod.ext
  · rw [complexFibreLineL2LineMetricScaleUnitary_onSmooth,
      complexFibreLineEnergySectionLineMetricScaleUnitary_apply, map_smul]
  · exact (complexFibreLineL2SmoothDbar_lineMetricScaleUnitary
      C σ hSmooth L P A H d hd f).symm

/-- Surjectivity uses the proved smooth linear equivalence, so no smooth
graph density or inverse comparison is an additional hypothesis. -/
theorem complexFibreLineMetricScaleGraphEquiv_smoothRange :
    W '' Set.range g0 = Set.range g1 := by
  ext z
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨u f, (complexFibreLineMetricScaleGraphEquiv_ofSmooth
      C σ hSmooth L P A H d hd f).symm⟩
  · rintro ⟨f, rfl⟩
    refine ⟨g0 ((u).symm f), ⟨(u).symm f, rfl⟩, ?_⟩
    rw [complexFibreLineMetricScaleGraphEquiv_ofSmooth, (u).apply_symm_apply]

/-- A continuous linear equivalence commutes with closure. Both closed
graphs here are the original closures of the actual smooth dbar graphs. -/
theorem complexFibreLineMetricScaleGraphEquiv_closedGraph :
    W '' (B0 : Set G0) = (B1 : Set G1) := by
  change W '' closure (Set.range g0) = closure (Set.range g1)
  rw [ContinuousLinearEquiv.image_closure, complexFibreLineMetricScaleGraphEquiv_smoothRange]

theorem complexFibreLineMetricScaleGraphEquiv_mem_iff (v : G0) :
    v ∈ B0 ↔ W v ∈ B1 := by
  have h := complexFibreLineMetricScaleGraphEquiv_closedGraph C σ hSmooth L P A H d hd
  constructor
  · intro hv
    have himage : W v ∈ (W '' (B0 : Set G0)) := ⟨v, hv, rfl⟩
    rw [h] at himage
    exact himage
  · intro hv
    have himage : W v ∈ (W '' (B0 : Set G0)) := by
      rw [h]
      exact hv
    obtain ⟨w, hw, heq⟩ := himage
    have he : w = v := (W).injective heq
    rwa [he] at hw

/-- The completed unitaries intertwine the graphs of the literal original
closed dbar operators, with no remaining scalar on the derivative side. -/
theorem complexFibreIntegratedDbarOperator_graph_lineMetricScale_iff
    (x : E0) (y : F0) :
    (x, y) ∈ (T0).graph ↔ (U x, V y) ∈ (T1).graph := by
  rw [complexFibreIntegratedDbarOperator_graph C σ hSmooth L P A H,
    complexFibreIntegratedDbarOperator_graph C σ hSmooth L P A Hd]
  change WithLp.toLp 2 (x, y) ∈ B0 ↔ WithLp.toLp 2 (U x, V y) ∈ B1
  have hh := complexFibreLineMetricScaleGraphEquiv_mem_iff
    C σ hSmooth L P A H d hd (WithLp.toLp 2 (x, y))
  have hpoint : W (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (U x, V y) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F1).injective
    exact complexFibreLineMetricScaleGraphEquiv_apply C σ hSmooth L P A H d hd x y
  simpa only [hpoint] using hh

end ArithCoh.Archimedean
