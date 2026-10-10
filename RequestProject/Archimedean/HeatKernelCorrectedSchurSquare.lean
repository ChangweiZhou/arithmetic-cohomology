module

public import RequestProject.Archimedean.HeatKernelSchurBasisSquareSum
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import RequestProject.Archimedean.HeatKernelEnvelopeSchur
public import RequestProject.Archimedean.HeatKernelParametrixSchur

/-! The literal corrected kernel is a difference of the existing genuine
Schur kernels. Its target support and square integrability follow from the
uncorrected support and the proved mass/sup bounds for the Volterra series. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

theorem measureHeatCorrectedKernel_target_zero
    (K E : ℝ → X → X → ℂ) {x : X} (hx : ∀ s z, K s x z = 0) (t : ℝ) (y : X) :
    measureHeatCorrectedKernel μ K E t x y = 0 := by
  simp [measureHeatCorrectedKernel, measureHeatParametrixTerm,
    measureHeatConvolution, spatialKernelCompose, hx]

variable {K E : ℝ → X → X → ℂ} {B C T t : ℝ}
  (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hK : MeasureHeatKernelEnvelope μ K (fun _ => B) T)
  (hE : MeasureHeatKernelEnvelope μ E (heatResidualProfile C 0) T)
  (ht : 0 < t) (htT : t ≤ T) (hsmall : 2 * Real.pi * C * Real.sqrt t < 1)

def measureHeatCorrectedSchurKernel : L2SchurKernel μ μ :=
  (measureHeatEnvelopeSchurKernel μ hK ht htT).difference
    (measureHeatParametrixSchurKernel μ hB hC hK hE ht htT hsmall)

theorem measureHeatCorrectedSchurKernel_kernel :
    (measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).kernel =
      measureHeatCorrectedKernel μ K E t := by
  funext x y
  simp only [measureHeatCorrectedSchurKernel, L2SchurKernel.difference_kernel,
    measureHeatEnvelopeSchurKernel_kernel, measureHeatParametrixSchurKernel,
    measureHeatParametrixTail, Nat.add_zero, measureHeatCorrectedKernel]

theorem measureHeatCorrectedSchurKernel_operator :
    (measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).operator =
      (measureHeatEnvelopeSchurKernel μ hK ht htT).operator -
        (measureHeatParametrixSchurKernel μ hB hC hK hE ht htT hsmall).operator :=
  L2SchurKernel.difference_operator _ _

theorem measureHeatCorrectedSchurKernel_sup_bound (x y : X) :
    ‖(measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).kernel x y‖ ≤
      B/t + (4*B*C / Real.sqrt t) * (1 - 2*Real.pi*C*Real.sqrt t)⁻¹ := by
  have htail := norm_measureHeatParametrixTail_le μ hB hC hK hE 0 ht htT hsmall x y
  simp only [pow_zero,mul_one] at htail
  change ‖K t x y - measureHeatParametrixTail μ K E 0 t x y‖ ≤ _
  exact (norm_sub_le _ _).trans (add_le_add (hK.sup_bound t ht htT x y) htail)

include hB hC hK hE ht htT hsmall in
theorem measureHeatCorrectedKernel_memLp_two_of_finite_target_support
    {D : Set X} (hD : MeasurableSet D) (hDfinite : μ D ≠ ⊤)
    (hsupport : ∀ x ∉ D, ∀ s z, K s x z = 0) :
    MemLp (Function.uncurry (measureHeatCorrectedKernel μ K E t)) 2 (μ.prod μ) ∧
      (∫ z : X × X, ‖measureHeatCorrectedKernel μ K E t z.1 z.2‖^2 ∂μ.prod μ) ≤
        ((B/t + (4*B*C / Real.sqrt t) * (1 - 2*Real.pi*C*Real.sqrt t)⁻¹) *
          (B + (2*B*C*Real.sqrt t) * (1 - 2*Real.pi*C*Real.sqrt t)⁻¹)) * μ.real D := by
  let S := measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall
  have hden : 0 < 1 - 2*Real.pi*C*Real.sqrt t := sub_pos.mpr hsmall
  have hsup : 0 ≤ B/t + (4*B*C / Real.sqrt t) * (1 - 2*Real.pi*C*Real.sqrt t)⁻¹ := by
    positivity
  have hsupp (x : X) (hx : x ∉ D) (y : X) : S.kernel x y = 0 := by
    rw [measureHeatCorrectedSchurKernel_kernel]
    exact measureHeatCorrectedKernel_target_zero μ K E (hsupport x hx) t y
  have h := kernel_memLp_two_of_finite_target_support μ μ S.kernel S.measurable
    hD hDfinite hsup S.rowConstant_nonneg S.row_integrable S.row_bound
    (measureHeatCorrectedSchurKernel_sup_bound μ hB hC hK hE ht htT hsmall) hsupp
  have hk : S.kernel = measureHeatCorrectedKernel μ K E t :=
    measureHeatCorrectedSchurKernel_kernel μ hB hC hK hE ht htT hsmall
  have hrow : S.rowConstant =
      B + (2*B*C*Real.sqrt t) * (1 - 2*Real.pi*C*Real.sqrt t)⁻¹ := rfl
  simpa only [hk,hrow] using h

theorem measureHeatCorrectedSchurKernel_hasSum_norm_sq
    {D : Set X} (hD : MeasurableSet D) (hDfinite : μ D ≠ ⊤)
    (hsupport : ∀ x ∉ D, ∀ s z, K s x z = 0)
    {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    HasSum (fun i => ‖(measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).operator (b i)‖^2)
      (∫ z : X × X, ‖measureHeatCorrectedKernel μ K E t z.1 z.2‖^2 ∂μ.prod μ) := by
  have hi := (measureHeatCorrectedKernel_memLp_two_of_finite_target_support
    μ hB hC hK hE ht htT hsmall hD hDfinite hsupport).1
  have hi' : MemLp (Function.uncurry
      (measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).kernel) 2 (μ.prod μ) := by
    rwa [measureHeatCorrectedSchurKernel_kernel]
  simpa only [measureHeatCorrectedSchurKernel_kernel] using
    (measureHeatCorrectedSchurKernel μ hB hC hK hE ht htT hsmall).hasSum_operator_norm_sq b hi'

end ArithCoh.Archimedean
