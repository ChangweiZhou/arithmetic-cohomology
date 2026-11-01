module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingActualMellinDeterminant

/-!
# Jorgenson Lemma 6.2 on the actual compact surface

Lemma 6.2 of the paper: under the constant rescaling µ_d = e^d µ of the metric,
log det*Δ_{µ_d} = log det*Δ_µ - d ζ_µ(0), and hence the structure constant
c_{Δ,µ} = log(det*Δ_µ / vol_µ) changes by -d (ζ_µ(0) + 1).

Here this is proved for the Laplacian that the Wentworth complex-fibre
infrastructure constructs on X_σ (the complex fibre of an arithmetic curve), for any
smooth area density A and hermitian metric H on any line sheaf L. The
determinant is `complexFibreIntegratedZetaDeterminant`, defined from the
operator's own eigenvalues. ζ(0) is the constant heat coefficient minus the number
of zero modes. The volume is the total area of A.

The operator is ∂̄*∂̄, while Jorgenson's Δ is a fixed constant multiple of it. A
fixed multiple k changes log det by ζ(0)·log k, which cancels in the
difference, so the scaling law has the same form for both.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open ArithCoh.Archimedean

namespace ArithCoh.Archimedean.AtlasPort.Lemma62Surface

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- ζ_µ(0): constant heat coefficient minus the number of zero modes. -/
def zetaZero : ℝ :=
  (complexFibreIntegratedHeatTwoTermExpansion 𝔛 P A H).constantTerm -
    (Nat.card (HeatZetaBridge.ZeroIndex
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H)) : ℝ)

/-- log det*Δ_µ. -/
def logDet : ℝ := Real.log (complexFibreIntegratedZetaDeterminant 𝔛 P A H)

/-- vol_µ, the total area of the density. -/
def vol : ℝ := (complexFibrePartitionHeatAreaIntegral 𝔛 P A).re

/-- The structure constant c_{Δ,µ} = log(det*Δ_µ / vol_µ). -/
def structureConst : ℝ := logDet 𝔛 P A H - Real.log (vol 𝔛 P A)

/-- ζ_µ(0) is the value at 0 of the actual spectral zeta function. -/
theorem zetaZero_eq :
    complexFibreIntegratedSpectralZeta 𝔛 P A H 0 =
      (zetaZero 𝔛 P A H : ℂ) := by
  rw [complexFibreIntegratedSpectralZeta_zero]
  unfold zetaZero
  rw [complexFibreIntegratedHeatTwoTermExpansion_constantTerm]
  push_cast
  ring

variable (d : ℝ)

local notation "Ad" =>
  complexFibreSmoothAreaDensityScale 𝔛 A (Real.exp d) (Real.exp_pos d)

/-- Lemma 6.2, determinant part: log det*Δ_{µ_d} = log det*Δ_µ - d ζ_µ(0). -/
theorem logDet_scale :
    logDet 𝔛 P Ad H = logDet 𝔛 P A H - d * zetaZero 𝔛 P A H := by
  have h := complexFibreAreaScale_actual_zetaDeterminant_ratio 𝔛 P A H
    (Real.exp d) (Real.exp_pos d)
  have h0 := complexFibreIntegratedZetaDeterminant_pos 𝔛 P A H
  have h1 := complexFibreIntegratedZetaDeterminant_pos 𝔛 P Ad H
  rw [div_eq_iff h0.ne'] at h
  unfold logDet zetaZero
  rw [h, Real.log_mul (Real.rpow_pos_of_pos (inv_pos.mpr (Real.exp_pos d)) _).ne' h0.ne',
    Real.log_rpow (inv_pos.mpr (Real.exp_pos d)), Real.log_inv, Real.log_exp]
  ring

/-- The total area scales by e^d. -/
theorem vol_scale : vol 𝔛 P Ad = Real.exp d * vol 𝔛 P A := by
  unfold vol complexFibrePartitionHeatAreaIntegral
  simp only [complexFibreSmoothAreaDensityScale_weight, Complex.ofReal_mul]
  have : ∀ i : P.frames,
      (∫ z : ℂ, complexFibrePartitionComplexWeightTest 𝔛 P i z *
        ((Real.exp d : ℂ) * (A.weight i.val z : ℂ))) =
      (Real.exp d : ℂ) * ∫ z : ℂ, complexFibrePartitionComplexWeightTest 𝔛 P i z *
        (A.weight i.val z : ℂ) := by
    intro i
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext z; ring
  simp only [this, ← Finset.mul_sum, Complex.re_ofReal_mul]

/-- **Lemma 6.2**: c_{Δ,µ_d} = c_{Δ,µ} - d (ζ_µ(0) + 1), for positive volume. -/
theorem lemma_6_2 (hvol : 0 < vol 𝔛 P A) :
    structureConst 𝔛 P Ad H =
      structureConst 𝔛 P A H - d * (zetaZero 𝔛 P A H + 1) := by
  unfold structureConst
  rw [logDet_scale, vol_scale, Real.log_mul (Real.exp_pos d).ne' hvol.ne', Real.log_exp]
  ring

end ArithCoh.Archimedean.AtlasPort.Lemma62Surface
