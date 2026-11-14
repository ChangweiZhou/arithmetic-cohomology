module

public import RequestProject.Jorgenson.Degeneration.PlumbingArbitraryBoundedCoefficients

/-! # The actual pinching A-period determines every form's neck residue

This applies the exact core integral to arbitrary global forms, whose bounded
sewing representation is now derived. In particular a vanishing pinching
A-period forces the residue term to vanish.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

theorem arbitrary_representation_core_period (a : Fay.CoeffSpace) (c : ℂ)
    (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ c (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) z) :
    period ω (Sum.inr ()) (corePoint τ) = c * ((2 * Real.pi : ℝ) * Complex.I) := by
  unfold period
  calc
    _ = ∫ t in (0 : ℝ)..1,
        sewnDifferential τ c (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1)
          (corePoint τ t) * deriv (corePoint τ) t := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hrep _ (corePoint_mem τ t), smul_eq_mul, mul_comm]
    _ = _ := sewnDifferential_core_period τ c _ _
      (Fay.coefficientFunction_holomorphic a 0) (Fay.coefficientFunction_holomorphic a 1)

theorem arbitrary_representation_residue (a : Fay.CoeffSpace) (c : ℂ)
    (hrep : ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ c (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) z) :
    c = period ω (Sum.inr ()) (corePoint τ) / ((2 * Real.pi : ℝ) * Complex.I) := by
  have hn : ((2 * Real.pi : ℝ) * Complex.I : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using Complex.two_pi_I_ne_zero
  exact (eq_div_iff hn).mpr
    (arbitrary_representation_core_period B τ S hcharts hfirst hsecond ω a c hrep).symm

theorem arbitrary_neck_zero_residue (e₁ e₂ : S.ι)
    (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
    (hzero : period ω (Sum.inr ()) (corePoint τ) = 0) :
    ∃ a : Fay.CoeffSpace, ∀ z ∈ τ.neck, coefficient ω (Sum.inr ()) z =
      sewnDifferential τ 0 (Fay.coefficientFunction a 0) (Fay.coefficientFunction a 1) z := by
  obtain ⟨a, c, hrep⟩ := arbitrary_neck_bounded_decomposition B τ S hcharts hfirst hsecond ω e₁ e₂ he₁ he₂
  have hc := arbitrary_representation_residue B τ S hcharts hfirst hsecond ω a c hrep
  rw [hzero, zero_div] at hc
  subst c
  exact ⟨a, hrep⟩

end ArithCoh.Jorgenson.Degeneration.Plumbing
