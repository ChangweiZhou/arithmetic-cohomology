import RequestProject.Parshin.PrymTorsionBudget.FullPacket
import RequestProject.Parshin.PrymTorsionBudget.Bosonization

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PrymTorsionBudget

/-- The actual normalized RR target subtracts R/12. -/
theorem corrected_budget_iff (B W D R H : ℝ)
    (hRR : 12 * B = 7 * W - 5 * D + R) :
    W ≤ 3 * D + H ↔ B - R / 12 ≤ (4 / 3) * D + (7 / 12) * H := by
  constructor <;> intro h <;> linarith

/-- To recover an upper bound for W from an independently proved budget
upper bound, it is a LOWER bound on the remainder that is needed. -/
theorem height_from_budget_upper_remainder_lower (B W D R C Rmin : ℝ)
    (hRR : 12 * B = 7 * W - 5 * D + R)
    (hB : B ≤ (4 / 3) * D + C) (hR : Rmin ≤ R) :
    W ≤ 3 * D + (12 * C - Rmin) / 7 := by
  linarith

/-- In the reverse direction the required remainder estimate is upper. -/
theorem budget_from_height_upper_remainder_upper (B W D R H Rmax : ℝ)
    (hRR : 12 * B = 7 * W - 5 * D + R)
    (hW : W ≤ 3 * D + H) (hR : R ≤ Rmax) :
    B ≤ (4 / 3) * D + (7 * H + Rmax) / 12 := by
  linarith

theorem averagedTorsion_half_log (logT : Fin 63 → ℝ) (logT₂ : ℝ) :
    averagedTorsion (fun η => logT η / 2) (logT₂ / 2) =
      spectralCombination logT₂ logT := by
  rw [averaged_torsion_63]
  rfl

/-- Upper control of the vertical twist sum and lower control of the
analytic correction have the same useful direction in the RR remainder. -/
theorem full_packet_remainder_lower (V τ : Fin 63 → ℝ)
    (κ d τ₂ Vmax Tmin : ℝ) (hV : (∑ η, V η) ≤ Vmax)
    (hT : Tmin ≤ averagedTorsion τ τ₂) :
    -(4 / 7) * Vmax - 5 * κ * d - 12 * d * Real.log 2 + 12 * Tmin ≤
      fullPacketRemainder V τ κ d τ₂ := by
  have hR : fullPacketRemainder V τ κ d τ₂ =
      -(4 / 7) * (∑ η, V η) - 5 * κ * d - 12 * d * Real.log 2 +
        12 * averagedTorsion τ τ₂ := by
    norm_num [fullPacketRemainder]
  rw [hR]
  linarith

/-- Exact correction consumers retain RR errors, finite H¹ torsion, and
changed integral extensions; none of them is silently set to zero. -/
theorem corrected_height_consumer (B W D R ε c C Rmin εmin cmin : ℝ)
    (hRR : 12 * B = 7 * W - 5 * D + R + ε + 12 * c)
    (hB : B ≤ (4 / 3) * D + C)
    (hR : Rmin ≤ R) (hε : εmin ≤ ε) (hc : cmin ≤ c) :
    W ≤ 3 * D + (12 * C - Rmin - εmin - 12 * cmin) / 7 := by
  linarith

/-- The scalar determinant estimate supplies the useful sign after the
partition ratio has been controlled below. This theorem consumes actual
bosonization identities rather than assuming the desired torsion bound. -/
theorem bosonized_remainder_lower (V logT Z : Fin 63 → ℝ)
    (κ d logT₂ b₄ b₈ DAr P Z₂ U A Vmax : ℝ)
    (h₂ : 0 < Z₂) (hZ : ∀ η, 0 < Z η)
    (hT₂ : logT₂ = b₈ - DAr / 2 + P / 2 + Real.log Z₂)
    (hT : ∀ η, logT η = b₄ - DAr / 2 + P / 2 + Real.log (Z η))
    (hD : DAr ≤ U)
    (hQ : Real.exp (-A) ≤ normalizedPartitionRatio P Z₂ Z)
    (hV : (∑ η, V η) ≤ Vmax) :
    -(4 / 7) * Vmax - 5 * κ * d - 12 * d * Real.log 2 +
      12 * ((6 * b₄ - b₈) / 2 - (5 / 4) * U - A / 2) ≤
      fullPacketRemainder V (fun η => logT η / 2) κ d (logT₂ / 2) := by
  apply full_packet_remainder_lower V (fun η => logT η / 2)
    κ d (logT₂ / 2) Vmax _ hV
  rw [averagedTorsion_half_log]
  exact spectral_lower_bound _ _ DAr U A _
    (normalizedPartitionRatio_pos P Z₂ Z h₂ hZ)
    (spectral_bosonization logT₂ b₄ b₈ DAr P Z₂ logT Z h₂ hZ hT₂ hT) hD hQ

end ArithCoh.Parshin.PrymTorsionBudget
