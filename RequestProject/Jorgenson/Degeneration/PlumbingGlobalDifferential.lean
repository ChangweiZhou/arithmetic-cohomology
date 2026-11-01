module

public import RequestProject.Jorgenson.Degeneration.PlumbingDifferentialAtlas
public import RequestProject.Jorgenson.Degeneration.FayCoefficientFunctions
public import RequestProject.Jorgenson.Degeneration.PlumbingCorePeriods

/-! # Global holomorphic differential from verified local sewing

The output lives on the original plumbing quotient. The remaining sewing input
is exactly one forward overlap identity, not existence of a global differential.
Its new A-period is computed on the actual core, independently of the tails.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials Fay

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ωW : Differential (openAtlas S B.exterior B.exterior_nonempty) ℂ)
variable (a : CoeffSpace) (r : ℂ)

/-- The exact local sewing identity to be obtained from the fixed third-kind
kernel and the solved Cauchy coefficient equation. -/
def ExteriorNeckMatch : Prop := ∀ i z, z ∈
    (transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ())).source →
  coefficient ωW i z = deriv
    (transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ())) z *
      sewnDifferential τ r (coefficientFunction a 0) (coefficientFunction a 1)
        (transition (differentialChart B τ S) (Sum.inl i) (Sum.inr ()) z)

def globalSewnDifferential (hmatch : ExteriorNeckMatch B τ S ωW a r) :
    Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ :=
  glue (exterior_openEmbedding B τ) (neck_openEmbedding B τ)
    (openAtlas S B.exterior B.exterior_nonempty) (neckDifferentialAtlas τ)
    (fiber_cover B τ) (differentialChart_holomorphic B τ S hcharts hfirst hsecond)
    ωW (neckHolomorphicDifferential τ r (coefficientFunction a 0) (coefficientFunction a 1)
      (coefficientFunction_holomorphic a 0) (coefficientFunction_holomorphic a 1))
    (by intro i j z hz; cases j; exact hmatch i z hz)

@[simp] theorem globalSewnDifferential_neck (hmatch : ExteriorNeckMatch B τ S ωW a r) (z : ℂ) :
    coefficient (globalSewnDifferential B τ S hcharts hfirst hsecond ωW a r hmatch)
      (Sum.inr ()) z = sewnDifferential τ r (coefficientFunction a 0) (coefficientFunction a 1) z := rfl

@[simp] theorem globalSewnDifferential_exterior (hmatch : ExteriorNeckMatch B τ S ωW a r)
    (i : S.ι) (z : ℂ) :
    coefficient (globalSewnDifferential B τ S hcharts hfirst hsecond ωW a r hmatch)
      (Sum.inl i) z = coefficient ωW i z := rfl

theorem globalSewnDifferential_core_period (hmatch : ExteriorNeckMatch B τ S ωW a r) :
    period (globalSewnDifferential B τ S hcharts hfirst hsecond ωW a r hmatch)
      (Sum.inr ()) (corePoint τ) = r * ((2 * Real.pi : ℝ) * Complex.I) := by
  unfold period
  simp only [globalSewnDifferential_neck, smul_eq_mul]
  simp_rw [mul_comm (deriv (corePoint τ) _)]
  exact sewnDifferential_core_period τ r _ _
    (coefficientFunction_holomorphic a 0) (coefficientFunction_holomorphic a 1)

end ArithCoh.Jorgenson.Degeneration.Plumbing
