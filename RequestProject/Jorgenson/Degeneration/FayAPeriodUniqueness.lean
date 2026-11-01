module

public import RequestProject.Jorgenson.Degeneration.FayArbitrarySewingEquation
public import RequestProject.Jorgenson.Degeneration.FayZeroCoefficients
public import RequestProject.Jorgenson.Degeneration.SurfaceDifferentialClasses

/-! # Actual plumbing forms are determined by their A-periods

The only classical completeness input is the fixed normalization's first-kind
basis. For the varying surface the zero-period uniqueness statement is proved:
remove the kernel principal parts, apply fixed-base uniqueness, derive the
actual sewing equation, and use its previously constructed Neumann inverse.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials Fay

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

theorem zero_class_of_a_periods {e₁ e₂ : S.ι} (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hτ : ‖τ.value‖ < D.radius) (hadm : D.columns.admissible τ.value)
    (m : ι → ℕ) (A : ∀ j, ChartChain (openAtlas S B.exterior B.exterior_nonempty) (m j))
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ m A)
    (hkernel : ∀ j k, (A j).integral (D.kernel k) = 0)
    (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)
    (hcore : period ω (Sum.inr ()) (corePoint τ) = 0)
    (hold : ∀ j, (exteriorChartChain τ hcharts hfirst hsecond (A j)).integral ω = 0) :
    classOf (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ω = 0 := by
  obtain ⟨a, hrep⟩ := arbitrary_neck_zero_residue B τ S hcharts hfirst hsecond ω e₁ e₂ he₁ he₂ hcore
  have hregular := fixedExteriorRemainder_regular B τ S hcharts hfirst hsecond ω D he₁ he₂ a hτ hrep
  have hperiod : ∀ j, (A j).integral (fixedExteriorRemainder B τ S hcharts hfirst hsecond ω D a hτ) = 0 :=
    fun j => fixedExteriorRemainder_period_zero B τ S hcharts hfirst hsecond ω D a hτ
      (A j) (hkernel j) (hold j)
  have hrem := F.zero_of_periods (fixedExteriorRemainder B τ S hcharts hfirst hsecond ω D a hτ)
    hregular hperiod
  have heq := arbitrary_sewing_equation B τ S hcharts hfirst hsecond ω D he₁ he₂ a hτ hrep hrem hadm
  have ha0 := D.columns.fixed_point_zero τ.value hadm a heq
  subst a
  have hnull : ∀ i z, z ∈ ((plumbingDifferentialAtlas B τ S hcharts hfirst hsecond).chart i).target →
      coefficient ω i z = 0 := by
    intro i z hz
    cases i with
    | inl i =>
      have h := hrem i z hz
      change coefficient ω (Sum.inl i) z - coefficient (D.correction 0 τ.value hτ) i z = 0 at h
      rw [D.correction_zero τ.value hτ] at h
      exact sub_eq_zero.mp h
    | inr i =>
      cases i
      change z ∈ (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target at hz
      rw [Opens.openPartialHomeomorphSubtypeCoe_target] at hz
      rw [hrep z hz]
      simp only [sewnDifferential, coefficientFunction_zero, zero_div, zero_add, mul_zero, sub_zero]
  have h := (classOf_eq_iff ω 0).mpr hnull
  simpa only [map_zero] using h

end ArithCoh.Jorgenson.Degeneration.Plumbing
