module
public import RequestProject.Jorgenson.Degeneration.SpinRadialBoundedMultiplier
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Actual radial cutoff adjoints and commuting multiplication -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (φ ψ : BoundedContinuousFunction ℝ ℂ)

theorem radialBoundedMultiplier_comm (u : RadialL2) :
    radialBoundedMultiplier φ (radialBoundedMultiplier ψ u) =
      radialBoundedMultiplier ψ (radialBoundedMultiplier φ u) := by
  rw [← radialBoundedMultiplier_mul,← radialBoundedMultiplier_mul,mul_comm φ ψ]

theorem radialBoundedMultiplier_pair (u v : RadialL2) :
    ⟪radialBoundedMultiplier φ u,v⟫_ℂ = ⟪u,radialBoundedMultiplier (star φ) v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialBoundedMultiplier_ae φ u,radialBoundedMultiplier_ae (star φ) v] with r hu hv
  rw [hu,hv]
  change v r * star (φ r * u r) = (star (φ r) * v r) * star (u r)
  rw [star_mul]
  ring

theorem radialBoundedMultiplier_real_pair (hφ : star φ = φ) (u v : RadialL2) :
    ⟪radialBoundedMultiplier φ u,v⟫_ℂ = ⟪u,radialBoundedMultiplier φ v⟫_ℂ := by
  rw [radialBoundedMultiplier_pair,hφ]

theorem radialBoundedMultiplier_real_selfAdjoint (hφ : star φ = φ) :
    IsSelfAdjoint (radialBoundedMultiplier φ) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (radialBoundedMultiplier_real_pair φ hφ)

end ArithCoh.Jorgenson.Degeneration.Spin
