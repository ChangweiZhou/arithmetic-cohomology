module

public import RequestProject.Archimedean.HeatKernelSchurConvolutionAbsolute
public import RequestProject.Archimedean.HeatStrongOperatorIntegral
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! Actual row/column mass estimates discharge all spatial and tested
absolute products for bounded inputs. Simple-function density then identifies
the literal convolution with its strongly acting Bochner operator on all L2. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace

namespace ArithCoh.Archimedean

variable
    (E F : ℝ → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (G : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    {p q : ℝ → ℝ} {T t : ℝ}
    (hE : MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (E τ).kernel) p T)
    (hF : MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (F τ).kernel) q T)
    (htT : t ≤ T) (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    {S : Set ℂ} (hS : IsCompact S)
    (hES : ∀ τ, 0 < τ → τ ≤ T → ∀ x ∉ S, ∀ z, (E τ).kernel x z = 0)
    (hkernel : ∀ x y, G.kernel x y =
      measureHeatConvolution (volume : Measure ℂ)
        (fun τ => (E τ).kernel) (fun τ => (F τ).kernel) t x y)

include hE hF htT hpq hS hES hkernel in
theorem chartSchur_timeConvolution_operator_of_ae_bound
    (u : (Lp ℂ 2 (volume : Measure ℂ))) {M : ℝ} (hM : 0 ≤ M) (hu : ∀ᵐ y ∂volume, ‖u y‖ ≤ M)
    (hQ : IntegrableOn (fun s => (E (t - s)).operator ((F s).operator u)) (Ioo 0 t)) :
    G.operator u = ∫ s in Ioo 0 t, (E (t - s)).operator ((F s).operator u) := by
  apply chartSchur_timeConvolution_operator E F G t u hkernel hQ
  · exact Eventually.of_forall (fun s => Eventually.of_forall (fun x =>
      (E (t - s)).integrable_comp_product_of_ae_bound (F s) u hu x))
  · exact Eventually.of_forall (fun x =>
      integrable_heatConvolution_row_input_time_product volume hE hF htT hpq u
        (Lp.stronglyMeasurable u).measurable hu x)
  · intro v
    exact integrable_heatConvolution_test_time_product hE hF htT hpq hS hES u v hM hu

include hE hF htT hpq hS hES hkernel in
/-- The strong integral is bounded by its integrable action profile, so the
bounded simple-function formula extends to every plane L2 input. -/
theorem chartSchur_timeConvolution_operator_of_envelopes
    (hQ : ∀ u : (Lp ℂ 2 (volume : Measure ℂ)),
      IntegrableOn (fun s => (E (t - s)).operator ((F s).operator u)) (Ioo 0 t))
    (b : ℝ → ℝ) (hb : IntegrableOn b (Ioo 0 t))
    (hbound : ∀ u : (Lp ℂ 2 (volume : Measure ℂ)), ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖(E (t - s)).operator ((F s).operator u)‖ ≤ b s * ‖u‖)
    (u : (Lp ℂ 2 (volume : Measure ℂ))) :
    G.operator u = ∫ s in Ioo 0 t, (E (t - s)).operator ((F s).operator u) := by
  let Q : ℝ → (Lp ℂ 2 (volume : Measure ℂ)) →L[ℂ] (Lp ℂ 2 (volume : Measure ℂ)) :=
    fun s => (E (t - s)).operator.comp (F s).operator
  let V := strongIntegralOperator (volume.restrict (Ioo 0 t)) Q hQ b hb hbound
  have he : (G.operator : (Lp ℂ 2 (volume : Measure ℂ)) → (Lp ℂ 2 (volume : Measure ℂ))) = (V : (Lp ℂ 2 (volume : Measure ℂ)) → (Lp ℂ 2 (volume : Measure ℂ))) := by
    have hd : DenseRange ((↑) : Lp.simpleFunc ℂ 2 (volume : Measure ℂ) → (Lp ℂ 2 (volume : Measure ℂ))) :=
      Lp.simpleFunc.denseRange (by norm_num)
    apply hd.equalizer G.operator.continuous V.continuous
    funext f
    obtain ⟨M, hM⟩ := (Lp.simpleFunc.toSimpleFunc f).exists_forall_norm_le
    have hf : ∀ᵐ y ∂volume, ‖(f : (Lp ℂ 2 (volume : Measure ℂ))) y‖ ≤ max M 0 := by
      filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f] with y hy
      rw [← hy]
      exact (hM y).trans (le_max_left M 0)
    exact chartSchur_timeConvolution_operator_of_ae_bound E F G hE hF htT hpq hS hES
      hkernel (f : (Lp ℂ 2 (volume : Measure ℂ))) (le_max_right M 0) hf (hQ (f : (Lp ℂ 2 (volume : Measure ℂ))))
  exact congrFun he u

end ArithCoh.Archimedean
