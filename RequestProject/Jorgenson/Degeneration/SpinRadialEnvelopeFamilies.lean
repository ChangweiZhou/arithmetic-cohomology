module
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualAction
public import RequestProject.Jorgenson.Degeneration.SpinRadialResidualOriginalOperator
public import RequestProject.Archimedean.HeatKernelSchurAlgebra

/-! # Actual Schur slices of the Gaussian, spin residual and residual resolvent -/
@[expose] public noncomputable section
open MeasureTheory Set
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialZeroSchur_operator :
    (L2SchurKernel.zeroKernel : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)).operator = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [(L2SchurKernel.zeroKernel : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)).coeFn_toL2 u,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h0
  change (L2SchurKernel.zeroKernel : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)).operator u x = (0 : RadialL2) x
  change (L2SchurKernel.zeroKernel : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ)).operator u x = _ at h1
  rw [h1, h0]
  simp only [L2SchurKernel.zeroKernel, zero_mul, integral_zero, Pi.zero_apply]

def radialEnvelopeFamily {K : ℝ → ℝ → ℝ → ℂ} {p : ℝ → ℝ} {T : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℝ) K p T) (t : ℝ) :
    L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ) :=
  if h : t ∈ Ioc 0 T then measureHeatEnvelopeSchurKernel volume hK h.1 h.2 else L2SchurKernel.zeroKernel

theorem radialEnvelopeFamily_kernel {K : ℝ → ℝ → ℝ → ℂ} {p : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℝ) K p T) (ht : 0 < t) (htT : t ≤ T) :
    (radialEnvelopeFamily hK t).kernel = K t := by
  rw [radialEnvelopeFamily, dif_pos (show t ∈ Ioc 0 T from ⟨ht, htT⟩)]
  rfl

theorem radialEnvelope_restrict_time {K : ℝ → ℝ → ℝ → ℂ} {p : ℝ → ℝ} {T S : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℝ) K p T) (hST : S ≤ T) :
    MeasureHeatKernelEnvelope (volume : Measure ℝ) K p S where
  measurable := hK.measurable
  nonneg := fun s hs hsS => hK.nonneg s hs (hsS.trans hST)
  row_integrable := fun s hs hsS => hK.row_integrable s hs (hsS.trans hST)
  column_integrable := fun s hs hsS => hK.column_integrable s hs (hsS.trans hST)
  row_mass := fun s hs hsS => hK.row_mass s hs (hsS.trans hST)
  column_mass := fun s hs hsS => hK.column_mass s hs (hsS.trans hST)
  sup_bound := fun s hs hsS => hK.sup_bound s hs (hsS.trans hST)

theorem spinRadialResidual_constant_envelope (ℓ k : ℝ) (hℓ : ℓ ≠ 0) :
    MeasureHeatKernelEnvelope (volume : Measure ℝ) (spinRadialResidualKernel ℓ k)
      (fun _ => radialPotentialBound ℓ k) 1 := by
  refine ⟨spinRadialResidualKernel_measurable ℓ k hℓ,
    fun _ _ _ => radialPotentialBound_nonneg ℓ k, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun t _ _ x => spinRadialResidualKernel_row_integrable ℓ k t x
  · exact fun t _ _ y => spinRadialResidualKernel_column_integrable ℓ k hℓ t y
  · exact fun t ht _ x => spinRadialResidualKernel_row_mass ℓ k hℓ ht x
  · exact fun t ht _ y => spinRadialResidualKernel_column_mass ℓ k hℓ ht y
  · intro t ht ht1 x y
    apply (spinRadialResidualKernel_sup ℓ k hℓ ht x y).trans
    have hs : Real.sqrt t ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
    have hts : t ≤ Real.sqrt t := by nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg t]
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr ht) ht).mpr
      (mul_le_mul_of_nonneg_left hts (radialPotentialBound_nonneg ℓ k))

theorem radialEnvelopeFamily_gaussian_operator {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (radialEnvelopeFamily spinRadialFreeGaussian_envelope t).operator = radialGaussianEvolution t := by
  rw [radialEnvelopeFamily, dif_pos (show t ∈ Ioc 0 1 from ⟨ht, ht1⟩), radialGaussianEvolution_positive ht]
  rfl

theorem radialEnvelopeFamily_residual_operator (ℓ k : ℝ) (hℓ : ℓ ≠ 0) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (u : RadialL2) :
    (radialEnvelopeFamily (spinRadialResidual_constant_envelope ℓ k hℓ) t).operator u =
      radialPotentialMultiplier ℓ k hℓ (radialGaussianEvolution t u) := by
  rw [radialEnvelopeFamily, dif_pos (show t ∈ Ioc 0 1 from ⟨ht, ht1⟩), radialGaussianEvolution_positive ht]
  exact spinRadialResidual_operator ℓ k hℓ t ht u

theorem radialEnvelopeFamily_resolvent_operator (ℓ k : ℝ) (hℓ : ℓ ≠ 0) (t : ℝ) :
    (radialEnvelopeFamily (spinRadialResolventKernel_envelope ℓ k hℓ) t).operator =
      spinRadialResolventAction ℓ k hℓ t := by
  by_cases h : t ∈ Ioc 0 (spinRadialResidualTime ℓ k)
  · rw [radialEnvelopeFamily, dif_pos h, spinRadialResolventAction, dif_pos h]
    rfl
  · rw [radialEnvelopeFamily, dif_neg h, spinRadialResolventAction, dif_neg h, radialZeroSchur_operator]

end ArithCoh.Jorgenson.Degeneration.Spin
