module
public import RequestProject.Jorgenson.Degeneration.SpinRadialPotentialBounds
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Actual bounded potential multiplication on the radial Hilbert space -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ k : ℝ) (hℓ : ℓ ≠ 0)

def radialPotentialBound : ℝ := (k / ℓ) ^ 2 + |k / ℓ|

include hℓ

theorem radialPotential_mul_memLp (u : RadialL2) :
    MemLp (fun r => (radialPotential ℓ k r : ℂ) * u r) 2 (volume : Measure ℝ) := by
  apply (Lp.memLp u).of_le_mul
  · exact ((Complex.continuous_ofReal.comp (radialPotential_contDiff hℓ k).continuous).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable u)
  · apply Eventually.of_forall
    intro r
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (radialPotential_abs_bound hℓ k r) (norm_nonneg _)

def radialPotentialMulLinear : RadialL2 →ₗ[ℂ] RadialL2 where
  toFun u := (radialPotential_mul_memLp ℓ k hℓ u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(radialPotential_mul_memLp ℓ k hℓ (u + v)).coeFn_toLp,
      (radialPotential_mul_memLp ℓ k hℓ u).coeFn_toLp,
      (radialPotential_mul_memLp ℓ k hℓ v).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((radialPotential_mul_memLp ℓ k hℓ u).toLp _)
        ((radialPotential_mul_memLp ℓ k hℓ v).toLp _)] with r h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(radialPotential_mul_memLp ℓ k hℓ (c • u)).coeFn_toLp,
      (radialPotential_mul_memLp ℓ k hℓ u).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((radialPotential_mul_memLp ℓ k hℓ u).toLp _)] with r h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
    change (radialPotential ℓ k r : ℂ) * (c * u r) = c * ((radialPotential ℓ k r : ℂ) * u r)
    ring

theorem radialPotentialMulLinear_ae (u : RadialL2) :
    (radialPotentialMulLinear ℓ k hℓ u : ℝ → ℂ) =ᵐ[volume]
      fun r => (radialPotential ℓ k r : ℂ) * u r :=
  (radialPotential_mul_memLp ℓ k hℓ u).coeFn_toLp

theorem radialPotentialMulLinear_norm (u : RadialL2) :
    ‖radialPotentialMulLinear ℓ k hℓ u‖ ≤ radialPotentialBound ℓ k * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [radialPotentialMulLinear_ae ℓ k hℓ u] with r hr
  rw [hr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (radialPotential_abs_bound hℓ k r) (norm_nonneg _)

def radialPotentialMultiplier : RadialL2 →L[ℂ] RadialL2 :=
  (radialPotentialMulLinear ℓ k hℓ).mkContinuous (radialPotentialBound ℓ k)
    (radialPotentialMulLinear_norm ℓ k hℓ)

theorem radialPotentialMultiplier_ae (u : RadialL2) :
    (radialPotentialMultiplier ℓ k hℓ u : ℝ → ℂ) =ᵐ[volume]
      fun r => (radialPotential ℓ k r : ℂ) * u r := radialPotentialMulLinear_ae ℓ k hℓ u

theorem radialPotentialMultiplier_symmetric (u v : RadialL2) :
    ⟪radialPotentialMultiplier ℓ k hℓ u, v⟫_ℂ =
      ⟪u, radialPotentialMultiplier ℓ k hℓ v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialPotentialMultiplier_ae ℓ k hℓ u,
    radialPotentialMultiplier_ae ℓ k hℓ v] with r hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem radialPotentialMultiplier_opNorm_le :
    ‖radialPotentialMultiplier ℓ k hℓ‖ ≤ radialPotentialBound ℓ k := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact add_nonneg (sq_nonneg _) (abs_nonneg _)
  · exact radialPotentialMulLinear_norm ℓ k hℓ

theorem radialPotentialMultiplier_isSelfAdjoint : IsSelfAdjoint (radialPotentialMultiplier ℓ k hℓ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (radialPotentialMultiplier_symmetric ℓ k hℓ)

end ArithCoh.Jorgenson.Degeneration.Spin
