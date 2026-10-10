module

public import RequestProject.Archimedean.ComplexFibreAreaScalingCompletionUnitary
public import RequestProject.Archimedean.ComplexFibreIntegratedDbarOperator
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# M2: the actual closed Dolbeault graph under constant area rescaling

Unlike the previously proved smooth-section identity, this file compares
the *Hilbert closure* of the actual original Dolbeault graph for A and cA.

The map on the genuine L² graph ambient is constructed explicitly:
  (x, y) ↦ (U_c(x), c^(-1/2) y),
where U_c is the already checked isometry of the completed degree-zero
L² spaces and the degree-one completed space is literally unchanged.
This map is a continuous complex-linear equivalence; it maps the ACTUAL
smooth graph to the ACTUAL scaled smooth graph. Since the original
unbounded operators are defined as closures of those smooth graphs,
the image of the *closed* graph is the scaled closed graph.

In particular, no eigenvalue-scaling assumption, Laplacian comparison,
Fredholm theorem, spectral multiplier, arbitrary heat operator, or
Quillen/Bott-Chern datum enters the proof.

DRAFT until the pinned Lean kernel verifies the producer and its audit.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance areaScaleGraphPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E0" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G0" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A H
local notation "G1" => ComplexFibreIntegratedGraphAmbient C σ hSmooth L P A1 H
local notation "T0" => complexFibreIntegratedDbarOperator C σ hSmooth L P A H
local notation "T1" => complexFibreIntegratedDbarOperator C σ hSmooth L P A1 H
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "U0" => complexFibreLineEnergySectionAreaScaleUnitary
  C σ hSmooth L P A H c hc
local notation "j0" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "j1" => complexFibreLineL2Embedding C σ hSmooth L P A1 H
local notation "alpha" => (Real.sqrt c : ℂ)⁻¹
local notation "d0" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A
local notation "d1" => complexFibreLineL2SmoothDbar C σ hSmooth L P H A1
local notation "g0" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A H
local notation "g1" => complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth L P A1 H
local notation "B0" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "B1" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A1 H

/-- The scale factor as an honest nonzero complex unit. -/
def complexFibreAreaScaleFormUnit : ℂˣ :=
  Units.mk0 alpha
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'))

/-- Multiplication by c^(-1/2) is a continuous linear automorphism
of the *same* actual degree-one L² Hilbert space. -/
def complexFibreAreaScaleFormEquiv : F ≃L[ℂ] F :=
  ContinuousLinearEquiv.smulLeft
    (complexFibreAreaScaleFormUnit c hc)

@[simp] theorem complexFibreAreaScaleFormEquiv_apply (y : F) :
    complexFibreAreaScaleFormEquiv C σ hSmooth L P H c hc y = alpha • y := by
  change (complexFibreAreaScaleFormUnit c hc) • y = _
  rfl

/-- A continuous complex-linear equivalence of the true Hilbert graph
ambients, not merely a map of abstract eigenvalue arrays. -/
def complexFibreAreaScaleGraphEquiv : G0 ≃L[ℂ] G1 :=
  ((WithLp.prodContinuousLinearEquiv 2 ℂ E0 F).trans
    ((U).toContinuousLinearEquiv.prodCongr
      (complexFibreAreaScaleFormEquiv C σ hSmooth L P H c hc))).trans
        (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).symm

/-- Explicit evaluation on the original L² graph ambient. -/
theorem complexFibreAreaScaleGraphEquiv_apply (x : E0) (y : F) :
    (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F)
      (complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc
        (WithLp.toLp 2 (x, y))) =
          (U x, alpha • y) := by
  change (U x, complexFibreAreaScaleFormEquiv C σ hSmooth L P H c hc y) =
    (U x, alpha • y)
  rw [complexFibreAreaScaleFormEquiv_apply]

/-- The graph map carries each literal smooth input/dbar pair to the
literal smooth input/dbar pair of the scaled area density. -/
theorem complexFibreAreaScaleGraphEquiv_ofSmooth
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc (g0 f) =
      g1 (U0 f) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).injective
  change (U (j0 f),
    complexFibreAreaScaleFormEquiv C σ hSmooth L P H c hc (d0 f)) =
      (j1 (U0 f), d1 (U0 f))
  apply Prod.ext
  · exact complexFibreLineL2AreaScaleUnitary_onSmooth C σ hSmooth L P A H c hc f
  · rw [complexFibreAreaScaleFormEquiv_apply]
    exact (complexFibreLineL2SmoothDbar_areaScaleUnitary
      C σ hSmooth L P A H c hc f).symm

/-- This map is ONTO the literal smooth graph, not just contained in
it: the original normalized smooth area comparison is a linear
equivalence and therefore surjective. -/
theorem complexFibreAreaScaleGraphEquiv_smoothRange :
    complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc ''
      (Set.range g0) = Set.range g1 := by
  ext z
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨U0 f, (complexFibreAreaScaleGraphEquiv_ofSmooth C σ hSmooth L P A H c hc f).symm⟩
  · rintro ⟨f, rfl⟩
    refine ⟨g0 ((U0).symm f), ⟨(U0).symm f, rfl⟩, ?_⟩
    rw [complexFibreAreaScaleGraphEquiv_ofSmooth,
      (U0).apply_symm_apply]

/-- The decisive CLOSED-GRAPH result. Both graphs are defined in the
accepted project as the topological closures of the *original* smooth
Dolbeault graphs. A continuous linear equivalence commutes with closure;
this proof does not assume the desired graph identity. -/
theorem complexFibreAreaScaleGraphEquiv_closedGraph :
    complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc ''
      (B0 : Set G0) = (B1 : Set G1) := by
  change complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc ''
      closure (Set.range g0) = closure (Set.range g1)
  rw [ContinuousLinearEquiv.image_closure,
    complexFibreAreaScaleGraphEquiv_smoothRange]

/-- Elementwise equivalence of the actual closed Hilbert graph:
no auxiliary diagonal/heat operator appears in the claim. -/
theorem complexFibreAreaScaleGraphEquiv_mem_iff (v : G0) :
    v ∈ B0 ↔
      complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc v ∈ B1 := by
  let W := complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc
  have h := complexFibreAreaScaleGraphEquiv_closedGraph C σ hSmooth L P A H c hc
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
    have he : w = v := W.injective heq
    rwa [he] at hw

/-- The graph transformation now relates the two LITERAL original
closed densely defined Dolbeault operators on completed L² spaces. -/
theorem complexFibreIntegratedDbarOperator_graph_areaScale_iff
    (x : E0) (y : F) :
    (x, y) ∈ (T0).graph ↔ (U x, alpha • y) ∈ (T1).graph := by
  rw [complexFibreIntegratedDbarOperator_graph C σ hSmooth L P A H,
    complexFibreIntegratedDbarOperator_graph C σ hSmooth L P A1 H]
  change WithLp.toLp 2 (x, y) ∈ B0 ↔
    WithLp.toLp 2 (U x, alpha • y) ∈ B1
  have hh := complexFibreAreaScaleGraphEquiv_mem_iff
    C σ hSmooth L P A H c hc (WithLp.toLp 2 (x, y))
  have hpoint :
      complexFibreAreaScaleGraphEquiv C σ hSmooth L P A H c hc
        (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (U x, alpha • y) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ E1 F).injective
    exact complexFibreAreaScaleGraphEquiv_apply C σ hSmooth L P A H c hc x y
  simpa only [hpoint] using hh

end ArithCoh.Archimedean
