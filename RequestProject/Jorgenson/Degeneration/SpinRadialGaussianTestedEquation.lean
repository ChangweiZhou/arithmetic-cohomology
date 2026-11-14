module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualOriginalOperator
public import RequestProject.Jorgenson.Degeneration.SpinRadialLaplacianCore
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Actual tested integrated spin parametrix equation without a time singularity -/
@[expose] public noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

def radialSpinTestLaplacian (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (f : RadialTest) : RadialL2 :=
  closedRadialLaplacian ℓ k hℓ ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩

theorem radialGaussianEvolution_continuousOn_nonneg (u : RadialL2) :
    ContinuousOn (fun t => radialGaussianEvolution t u) (Ici 0) := by
  intro t ht
  by_cases he : t = 0
  · subst t
    have hh : ContinuousAt (fun s => radialGaussianEvolution s u) 0 := by
      change Tendsto (fun s => radialGaussianEvolution s u) (𝓝 0) (𝓝 (radialGaussianEvolution 0 u))
      rw [radialGaussianEvolution_zero]
      exact radialGaussianEvolution_initial_all u
    exact hh.continuousWithinAt
  · exact (radialGaussianEvolution_continuousAt (lt_of_le_of_ne ht (Ne.symm he)) u).continuousWithinAt

theorem radialGaussianEvolution_tested_hasDerivAt (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (f : RadialTest) {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    HasDerivAt (fun s => ⟪testL2 f, radialGaussianEvolution s u⟫_ℂ)
      (-⟪radialSpinTestLaplacian ℓ k hℓ f, radialGaussianEvolution t u⟫_ℂ +
        ⟪testL2 f, radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t u)⟫_ℂ) t := by
  let E := (innerSL ℂ (testL2 f)).restrictScalars ℝ
  have hd := E.hasFDerivAt.comp_hasDerivAt t (radialGaussianEvolution_apply_hasDerivAt ht u)
  have hsym := closedRadialLaplacian_formalAdjoint ℓ k hℓ
    ⟨testL2 f, testL2_mem_laplacianDomain ℓ k hℓ f⟩
    ⟨radialGaussianEvolution t u, radialGaussianEvolution_mem_spinDomain ℓ k hℓ ht u⟩
  have he := congrArg (fun v : RadialL2 => ⟪testL2 f, v⟫_ℂ)
    (spinRadialGaussian_original_residual ℓ k hℓ ht u)
  dsimp only at he
  rw [inner_add_right, spinRadialResidual_operator ℓ k hℓ t ht u,
    ← radialGaussianEvolution_positive ht, ← hsym] at he
  have he' : ⟪testL2 f, radialGaussianSecondOperator t ht u⟫_ℂ =
      -⟪radialSpinTestLaplacian ℓ k hℓ f, radialGaussianEvolution t u⟫_ℂ +
        ⟪testL2 f, radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t u)⟫_ℂ := by
    change ⟪testL2 f, radialGaussianSecondOperator t ht u⟫_ℂ +
      ⟪radialSpinTestLaplacian ℓ k hℓ f, radialGaussianEvolution t u⟫_ℂ = _ at he
    linear_combination he
  change HasDerivAt (fun s => ⟪testL2 f, radialGaussianEvolution s u⟫_ℂ)
    ⟪testL2 f, radialGaussianSecondOperator t ht u⟫_ℂ t at hd
  rwa [he'] at hd


/-- The actual integrated original-spin parametrix identity. Moving the original
Laplacian to the fixed compact test produces a continuous, genuinely integrable
right side all the way to the strong initial value. -/
theorem radialGaussianEvolution_tested_integrated (ℓ k : ℝ) (hℓ : ℓ ≠ 0)
    (f : RadialTest) {t : ℝ} (ht : 0 < t) (u : RadialL2) :
    ⟪testL2 f, radialGaussianEvolution t u⟫_ℂ = ⟪testL2 f, u⟫_ℂ +
      ∫ s in (0 : ℝ)..t,
        -⟪radialSpinTestLaplacian ℓ k hℓ f, radialGaussianEvolution s u⟫_ℂ +
        ⟪testL2 f, radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution s u)⟫_ℂ := by
  let F : ℝ → ℂ := fun s => ⟪testL2 f, radialGaussianEvolution s u⟫_ℂ
  let g : ℝ → ℂ := fun s => -⟪radialSpinTestLaplacian ℓ k hℓ f, radialGaussianEvolution s u⟫_ℂ +
    ⟪testL2 f, radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution s u)⟫_ℂ
  let D : RadialL2 →L[ℂ] ℂ := -(innerSL ℂ (radialSpinTestLaplacian ℓ k hℓ f)) +
    (innerSL ℂ (testL2 f)).comp (radialPotentialMultiplier ℓ k hℓ)
  have hc : ContinuousOn (fun s => radialGaussianEvolution s u) (Icc 0 t) :=
    (radialGaussianEvolution_continuousOn_nonneg u).mono (fun _ h => h.1)
  have hFc : ContinuousOn F (Icc 0 t) :=
    (innerSL ℂ (testL2 f)).continuous.comp_continuousOn hc
  have hgc : ContinuousOn g (Icc 0 t) := D.continuous.comp_continuousOn hc
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hFc
    (fun s hs => radialGaussianEvolution_tested_hasDerivAt ℓ k hℓ f hs.1 u)
    (hgc.intervalIntegrable_of_Icc ht.le)
  change (∫ s in (0 : ℝ)..t, g s) = F t - F 0 at hh
  have h0 : F 0 = ⟪testL2 f, u⟫_ℂ := by dsimp [F]; rw [radialGaussianEvolution_zero]
  rw [h0] at hh
  exact (sub_eq_iff_eq_add.mp hh.symm).trans (add_comm _ _)

end ArithCoh.Jorgenson.Degeneration.Spin
