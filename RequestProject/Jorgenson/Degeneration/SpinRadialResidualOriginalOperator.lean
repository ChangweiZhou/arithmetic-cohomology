module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualKernel
public import RequestProject.Jorgenson.Degeneration.SpinRadialGaussianOperatorPDE
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianPerturbation

/-! # The literal residual is attached to the SAME original spin Laplacian -/
@[expose] public noncomputable section
open MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

def spinRadialResidualSchur (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) where
  kernel := spinRadialResidualKernel ℓ k t
  measurable := by
    change Measurable (fun p : ℝ × ℝ => spinRadialResidualKernel ℓ k t p.1 p.2)
    exact (spinRadialResidualKernel_measurable ℓ k hℓ).comp
      (f := fun p : ℝ × ℝ => (t, p.1, p.2))
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  rowConstant := radialPotentialBound ℓ k
  columnConstant := radialPotentialBound ℓ k
  rowConstant_nonneg := radialPotentialBound_nonneg ℓ k
  columnConstant_nonneg := radialPotentialBound_nonneg ℓ k
  row_integrable x := (spinRadialResidualKernel_row_integrable ℓ k t x).norm
  column_integrable y := (spinRadialResidualKernel_column_integrable ℓ k hℓ t y).norm
  row_bound := spinRadialResidualKernel_row_mass ℓ k hℓ ht
  column_bound := spinRadialResidualKernel_column_mass ℓ k hℓ ht

theorem spinRadialResidual_operator (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) (ht : 0 < t) (u : RadialL2) :
    (spinRadialResidualSchur ℓ k hℓ t ht).operator u =
      radialPotentialMultiplier ℓ k hℓ (radialGaussianOperator t ht u) := by
  apply Lp.ext
  filter_upwards [(spinRadialResidualSchur ℓ k hℓ t ht).coeFn_toL2 u,
    radialPotentialMultiplier_ae ℓ k hℓ (radialGaussianOperator t ht u),
    radialGaussianOperator_ae t ht u] with x h1 h2 h3
  change (spinRadialResidualSchur ℓ k hℓ t ht).operator u x = _ at h1
  rw [h1, h2, h3, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    change ((radialPotential ℓ k x : ℂ) * (radialGaussianKernel t x y : ℂ)) * u y = _
    ring

theorem radialGaussianEvolution_mem_spinDomain (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialGaussianEvolution t u ∈ (closedRadialLaplacian ℓ k hℓ).domain :=
  (spinLaplacian_domain_iff_free ℓ k hℓ _).mpr (radialGaussianEvolution_mem_originalDomain ℓ hℓ ht u)

/-- The actual free Gaussian is a parametrix for the SAME original spin radial
operator: its strong derivative plus the original spin action is precisely the
literal residual integral kernel operator. -/
theorem spinRadialGaussian_original_residual (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    radialGaussianSecondOperator t ht u + closedRadialLaplacian ℓ k hℓ
      ⟨radialGaussianEvolution t u, radialGaussianEvolution_mem_spinDomain ℓ k hℓ ht u⟩ =
      (spinRadialResidualSchur ℓ k hℓ t ht).operator u := by
  rw [spinLaplacian_action_free, radialGaussianEvolution_original_action ℓ hℓ ht u,
    spinRadialResidual_operator ℓ k hℓ t ht u, ← radialGaussianEvolution_positive ht]
  abel

end ArithCoh.Jorgenson.Degeneration.Spin
