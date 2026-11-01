module

public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentialGluing
public import RequestProject.Jorgenson.Degeneration.SurfaceOpenDifferentials
public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.PlumbingLaurentDifferential

/-! # The exterior-and-neck differential atlas of the actual plumbing fiber

The fixed exterior atlas and the single actual neck chart are lifted through the
quotient inclusions. This is the finite surface interface for differential sewing.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

def neckDifferentialAtlas (τ : Parameter) : FiniteHolAtlas τ.neck where
  ι := Unit
  fintype := inferInstance
  chart _ := τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty
  cover z := ⟨(), mem_univ z⟩
  holo _ _ := symm_trans_mem_contDiffGroupoid _

def differentialChart (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) :
    S.ι ⊕ Unit → OpenPartialHomeomorph (Fiber B τ) ℂ :=
  liftedChart (exterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (openAtlas S B.exterior B.exterior_nonempty).chart (neckDifferentialAtlas τ).chart

theorem differentialChart_cross (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i : S.ι) :
    transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ()) ∈ complexGroupoid := by
  apply complexGroupoid.mem_of_eqOnSource
    (overlap_holomorphic_chart B τ hfirst hsecond (S.chart i) (hcharts i))
  exact OpenGluing.cross_lift_transition (overlap B τ)
    ((S.chart i).subtypeRestr B.exterior_nonempty)
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty)

theorem differentialChart_holomorphic (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) (i j : S.ι ⊕ Unit) :
    transition (differentialChart B τ S) i j ∈ complexGroupoid := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [differentialChart, transition, liftedChart,
        OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact (openAtlas S B.exterior B.exterior_nonempty).holo i j
    | inr j => cases j; exact differentialChart_cross B τ S hcharts hfirst hsecond i
  | inr i =>
    cases i
    cases j with
    | inl j =>
      have h := complexGroupoid.symm (differentialChart_cross B τ S hcharts hfirst hsecond j)
      simpa only [transition, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
        OpenPartialHomeomorph.symm_symm] using h
    | inr j =>
      cases j
      simp only [differentialChart, transition, liftedChart,
        OpenPartialHomeomorph.lift_openEmbedding_trans]
      exact (neckDifferentialAtlas τ).holo () ()

def plumbingDifferentialAtlas (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X) : FiniteHolAtlas (Fiber B τ) :=
  gluedAtlas (exterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (openAtlas S B.exterior B.exterior_nonempty) (neckDifferentialAtlas τ)
    (fiber_cover B τ) (differentialChart_holomorphic B τ S hcharts hfirst hsecond)

/-- The previously proved local Laurent coefficient as an actual covector
on the neck's shared finite atlas. -/
def neckHolomorphicDifferential (τ : Parameter) (r : ℂ) (f₁ f₂ : ℂ → ℂ)
    (h₁ : DifferentiableOn ℂ f₁ (Metric.ball 0 1))
    (h₂ : DifferentiableOn ℂ f₂ (Metric.ball 0 1)) : Differential (neckDifferentialAtlas τ) ℂ := by
  refine ⟨fun _ => sewnDifferential τ r f₁ f₂, ?_, ?_⟩
  · intro i
    change DifferentiableOn ℂ (sewnDifferential τ r f₁ f₂)
      (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target
    rw [Opens.openPartialHomeomorphSubtypeCoe_target]
    exact sewnDifferential_holomorphic τ r f₁ f₂ h₁ h₂
  · intro i j z hz
    cases i; cases j
    rw [transition_deriv_self (neckDifferentialAtlas τ).chart () hz.1, one_smul]
    exact (congrArg (sewnDifferential τ r f₁ f₂)
      (((neckDifferentialAtlas τ).chart ()).right_inv hz.1)).symm

end ArithCoh.Jorgenson.Degeneration.Plumbing
