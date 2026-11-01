module

public import RequestProject.Jorgenson.Degeneration.SpinRadialClosedFactor
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The complete Hilbert graph of the actual closed spin factor

This is the same test-graph closure, with its genuine Hilbert graph norm.
The input projection is injective and has dense range by the previously
proved weak identity and density of original radial tests.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

abbrev RadialGraphAmbient := WithLp 2 (RadialL2 × RadialL2)

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

def factorHilbertGraph : Submodule ℂ RadialGraphAmbient :=
  (factorClosedGraph ℓ k hℓ).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap

theorem factorHilbertGraph_isClosed : IsClosed (factorHilbertGraph ℓ k hℓ : Set RadialGraphAmbient) :=
  (LinearMap.range (factorTestGraph ℓ k hℓ)).isClosed_topologicalClosure.preimage
    (WithLp.prodContinuousLinearEquiv 2 ℂ RadialL2 RadialL2).continuous

instance : CompleteSpace (factorHilbertGraph ℓ k hℓ) :=
  (factorHilbertGraph_isClosed ℓ k hℓ).completeSpace_coe

def graphInput : factorHilbertGraph ℓ k hℓ →L[ℂ] RadialL2 :=
  (WithLp.fstL 2 ℂ _ _).comp (factorHilbertGraph ℓ k hℓ).subtypeL

def graphDerivative : factorHilbertGraph ℓ k hℓ →L[ℂ] RadialL2 :=
  (WithLp.sndL 2 ℂ _ _).comp (factorHilbertGraph ℓ k hℓ).subtypeL

theorem graph_mem (u : factorHilbertGraph ℓ k hℓ) :
    (graphInput ℓ k hℓ u, graphDerivative ℓ k hℓ u) ∈ (closedFactor ℓ k hℓ).graph := by
  rw [closedFactor_graph]
  exact u.property

theorem graphInput_injective : Function.Injective (graphInput ℓ k hℓ) := by
  intro u v huv
  have hD : graphDerivative ℓ k hℓ u = graphDerivative ℓ k hℓ v :=
    (closedFactor ℓ k hℓ).mem_graph_snd_inj (graph_mem ℓ k hℓ u) (graph_mem ℓ k hℓ v) huv
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℂ _).injective
  exact Prod.ext huv hD

def graphOfTest (f : RadialTest) : factorHilbertGraph ℓ k hℓ :=
  ⟨WithLp.toLp 2 (testL2 f, testL2 (testFactor ℓ k hℓ f)), factorTestGraph_mem ℓ k hℓ f⟩

@[simp] theorem graphOfTest_input (f : RadialTest) :
    graphInput ℓ k hℓ (graphOfTest ℓ k hℓ f) = testL2 f := rfl

@[simp] theorem graphOfTest_derivative (f : RadialTest) :
    graphDerivative ℓ k hℓ (graphOfTest ℓ k hℓ f) = testL2 (testFactor ℓ k hℓ f) := rfl

theorem graphInput_denseRange : DenseRange (graphInput ℓ k hℓ) := by
  apply denseRange_testL2.mono
  rintro _ ⟨f, rfl⟩
  exact ⟨graphOfTest ℓ k hℓ f, rfl⟩

/-- The norm is the literal sum of the input and spin-factor squared norms. -/
theorem graph_inner (u v : factorHilbertGraph ℓ k hℓ) :
    ⟪u, v⟫_ℂ = ⟪graphInput ℓ k hℓ u, graphInput ℓ k hℓ v⟫_ℂ +
      ⟪graphDerivative ℓ k hℓ u, graphDerivative ℓ k hℓ v⟫_ℂ := rfl

theorem graph_norm_sq (u : factorHilbertGraph ℓ k hℓ) :
    ‖u‖ ^ 2 = ‖graphInput ℓ k hℓ u‖ ^ 2 + ‖graphDerivative ℓ k hℓ u‖ ^ 2 := by
  exact WithLp.prod_norm_sq_eq_of_L2 _

end ArithCoh.Jorgenson.Degeneration.Spin
