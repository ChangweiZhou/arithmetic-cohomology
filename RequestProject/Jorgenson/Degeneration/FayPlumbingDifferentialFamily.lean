module

public import RequestProject.Jorgenson.Degeneration.FayFixedKernelData

/-! # Actual plumbing differentials from fixed normalization kernel data

The varying exterior forms, regular function identities, both branch matches,
the all-chart quotient covector law, and the global fiber differential are all
constructed. Only fixed-normalization kernel data is supplied. No varying
ExteriorNeckMatch hypothesis remains in this construction.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

theorem exterior_first (D : FixedKernelData B S e₁ e₂) (τ : Parameter)
    (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (x : B.exterior) (hx : x ∈ (firstBranch B τ).source) :
    coefficient (D.exterior τ.value hτ) e₁ (B.first x) =
      sewnDifferential τ D.residue (coefficientFunction (D.coefficients τ.value) 0)
        (coefficientFunction (D.coefficients τ.value) 1) (B.first x) := by
  have hp := firstBranch_source B τ x hx
  exact sewnExterior_firstBranch D.seed D.kernel D.seedRegular D.regular
    (D.coefficients τ.value) τ D.radius D.radius_pos hτ e₁ D.residue (B.first x)
    (D.radius_lt_quarter.trans (B.exterior_norm_first x hp.1))
    (D.seed_first x hp.1 hp.2) (D.kernel_first_regular x hp.1 hp.2)
    (D.kernel_first_principal x hp.1 hp.2) (D.regular_identity τ.value hτ ha 0 hp.2)

theorem exterior_second (D : FixedKernelData B S e₁ e₂) (τ : Parameter)
    (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (x : B.exterior) (hx : x ∈ (secondBranch B τ).source) :
    coefficient (D.exterior τ.value hτ) e₂ (B.second x) =
      sewnDifferential τ (-D.residue) (coefficientFunction (D.coefficients τ.value) 1)
        (coefficientFunction (D.coefficients τ.value) 0) (B.second x) := by
  have hp := secondBranch_source B τ x hx
  exact sewnExterior_secondBranch D.seed D.kernel D.seedRegular D.regular
    (D.coefficients τ.value) τ D.radius D.radius_pos hτ e₂ D.residue (B.second x)
    (D.radius_lt_quarter.trans (B.exterior_norm_second x hp.1))
    (D.seed_second x hp.1 hp.2) (D.kernel_second_regular x hp.1 hp.2)
    (D.kernel_second_principal x hp.1 hp.2) (D.regular_identity τ.value hτ ha 1 hp.2)

theorem exteriorNeckMatch (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value) :
    ExteriorNeckMatch B τ S (D.exterior τ.value hτ) (D.coefficients τ.value) D.residue :=
  exteriorNeckMatch_of_marked τ S e₁ e₂ he₁ he₂ (D.exterior τ.value hτ)
    (D.coefficients τ.value) D.residue (D.exterior_first τ hτ ha) (D.exterior_second τ hτ ha)

variable [ChartedSpace ℂ X]

/-- A genuine global holomorphic differential on the original plumbing
quotient, constructed using only fixed-normalization kernel inputs. -/
def differential (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value) :
    Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ :=
  globalSewnDifferential B τ S hcharts hfirst hsecond (D.exterior τ.value hτ)
    (D.coefficients τ.value) D.residue (D.exteriorNeckMatch he₁ he₂ τ hτ ha)

theorem differential_core_period (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value) :
    period (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) (Sum.inr ()) (corePoint τ) =
      D.residue * ((2 * Real.pi : ℝ) * Complex.I) :=
  globalSewnDifferential_core_period B τ S hcharts hfirst hsecond (D.exterior τ.value hτ)
    (D.coefficients τ.value) D.residue (D.exteriorNeckMatch he₁ he₂ τ hτ ha)

/-- Every fixed exterior curve retains its seed period when the fixed
normalized third-kind kernels have zero period on that curve. -/
theorem differential_exterior_period (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (i : S.ι) (γ : ℝ → ℂ)
    (hseed : IntervalIntegrable (fun t => deriv γ t • coefficient D.seed i (γ t))
      MeasureTheory.volume 0 1)
    (hkernel : ∀ j, IntervalIntegrable (fun t => deriv γ t • coefficient (D.kernel j) i (γ t))
      MeasureTheory.volume 0 1)
    (hzero : ∀ j, period (D.kernel j) i γ = 0) :
    period (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) (Sum.inl i) γ =
      period D.seed i γ := by
  change period (D.exterior τ.value hτ) i γ = _
  exact sewnExterior_period D.seed D.kernel (D.coefficients τ.value) τ.value D.radius
    D.radius_pos hτ i γ hseed hkernel hzero

/-- A uniform first-order coefficient estimate for the actual global
fiber form on each fixed exterior chart. All constants are fixed-base data. -/
theorem differential_exterior_error (D : FixedKernelData B S e₁ e₂)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (τ : Parameter) (hτ : ‖τ.value‖ < D.radius) (ha : D.columns.admissible τ.value)
    (hsmall : ‖τ.value‖ ≤ D.radius / 2) (i : S.ι) (z : ℂ) :
    ‖coefficient (D.differential he₁ he₂ hcharts hfirst hsecond τ hτ ha) (Sum.inl i) z -
      coefficient D.seed i z‖ ≤
      (2 * Real.pi * ((2 * ‖D.seedCoefficients‖) / (Real.pi * D.radius)) *
        (‖coefficient (D.kernel 0) i z‖ + ‖coefficient (D.kernel 1) i z‖)) * ‖τ.value‖ := by
  change ‖coefficient (D.exterior τ.value hτ) i z - coefficient D.seed i z‖ ≤ _
  apply (sewnExterior_first_order D.seed D.kernel (D.coefficients τ.value) τ.value D.radius
    D.radius_pos hτ hsmall i z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact div_le_div_of_nonneg_right (D.coefficients_norm τ.value ha)
    (mul_nonneg Real.pi_pos.le D.radius_pos.le)

end ArithCoh.Jorgenson.Degeneration.Fay.FixedKernelData
