module
public import RequestProject.Jorgenson.Degeneration.SpinRadialHeatBoundedRepresentative

/-! # Self-adjoint native radial spin heat and its pointwise semigroup -/
@[expose] public noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Spin

variable (ℓ : ℝ) (hℓ : ℓ ≠ 0) (n : ℤ)

theorem radialModeHeat_isSelfAdjoint (t : ℝ) : IsSelfAdjoint (radialModeHeat ℓ hℓ n t) := by
  have hc : IsSelfAdjoint (cylinderHeatPositiveTime ℓ hℓ t) :=
    cfc_predicate (R := ℝ) (p := IsSelfAdjoint) _ _
  simpa only [ContinuousLinearMap.comp_assoc] using
    hc.adjoint_conj (cylinderModeEmbedding n).toContinuousLinearMap

theorem radialModeHeat_inner (t : ℝ) (u v : RadialL2) :
    ⟪radialModeHeat ℓ hℓ n t u,v⟫_ℂ = ⟪u,radialModeHeat ℓ hℓ n t v⟫_ℂ :=
  (radialModeHeat_isSelfAdjoint ℓ hℓ n t).isSymmetric u v

/-- Equality of the actual continuous representatives follows from the native
L2 semigroup and the full-support radial volume measure. -/
theorem radialModeHeatBounded_add {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (u : RadialL2) :
    radialModeHeatBounded ℓ hℓ n (add_pos hs ht) u =
      radialModeHeatBounded ℓ hℓ n hs (radialModeHeat ℓ hℓ n t u) := by
  apply DFunLike.ext'
  apply ((radialModeHeatBounded ℓ hℓ n (add_pos hs ht) u).continuous.ae_eq_iff_eq volume
    (radialModeHeatBounded ℓ hℓ n hs (radialModeHeat ℓ hℓ n t u)).continuous).mp
  filter_upwards [radialModeHeatBounded_ae ℓ hℓ n (add_pos hs ht) u,
    radialModeHeatBounded_ae ℓ hℓ n hs (radialModeHeat ℓ hℓ n t u)] with x h1 h2
  rw [h1,h2,radialModeHeat_add ℓ hℓ n hs ht]

end ArithCoh.Jorgenson.Degeneration.Spin
