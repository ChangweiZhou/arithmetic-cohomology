module
public import RequestProject.Jorgenson.Degeneration.SpinRadialConvolutionTestFubini
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Actual radial kernel time convolution equals Bochner operator convolution -/
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction
namespace ArithCoh.Jorgenson.Degeneration.Spin
open ArithCoh.Archimedean

theorem radialHeatConvolution_operator_on_test
    {K L : ℝ → ℝ → ℝ → ℂ} {p q : ℝ → ℝ} {T t : ℝ}
    (hK : MeasureHeatKernelEnvelope (volume : Measure ℝ) K p T)
    (hL : MeasureHeatKernelEnvelope (volume : Measure ℝ) L q T)
    (htT : t ≤ T)
    (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    (E F : ℝ → L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ))
    (hE : ∀ r, 0 < r → r ≤ T → (E r).kernel = K r)
    (hF : ∀ r, 0 < r → r ≤ T → (F r).kernel = L r)
    (G : L2SchurKernel (volume : Measure ℝ) (volume : Measure ℝ))
    (hG : ∀ x y, G.kernel x y = measureHeatConvolution volume K L t x y)
    (f : RadialTest)
    (hQ : IntegrableOn (fun s => (E (t - s)).operator ((F s).operator (testL2 f))) (Ioo 0 t)) :
    G.operator (testL2 f) =
      ∫ s in Ioo 0 t, (E (t - s)).operator ((F s).operator (testL2 f)) := by
  let u := testL2 f
  let M := ‖(f : ℝ →ᵇ ℂ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hu : ∀ᵐ y ∂volume, ‖u y‖ ≤ M := (coeFn_testL2 f).mono fun y hy => by
    rw [hy]
    exact (f : ℝ →ᵇ ℂ).norm_coe_le_norm y
  let Q : ℝ → RadialL2 := fun s => (E (t - s)).operator ((F s).operator u)
  let k : ℝ → ℝ → ℂ := fun s x => ∫ y, spatialKernelCompose volume (K (t - s)) (L s) x y * u y
  have habs (x : ℝ) : Integrable (fun w : ℝ × ℝ =>
      spatialKernelCompose volume (K (t - w.1)) (L w.1) x w.2 * u w.2)
      ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℝ)) :=
    integrable_heatConvolution_row_input_time_product volume hK hL htT hpq
      u (Lp.stronglyMeasurable u).measurable hu x
  symm
  apply radialL2_integral_columns_eq_of_test Q k (G.operator u) hQ
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hτ : 0 < t - s := sub_pos.mpr hs.2
    have hτT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
    have hh := (E (t - s)).comp_ae_eq_spatial_integral (F s) u
      (ae_of_all _ fun x => (E (t - s)).integrable_comp_product_of_ae_bound (F s) u hu x)
    simpa only [hE (t - s) hτ hτT, hF s hs.1 (hs.2.le.trans htT), spatialKernelCompose] using hh
  · exact ae_of_all _ fun x => (habs x).integral_prod_left
  · filter_upwards [G.coeFn_toL2 u] with x hx
    change G.operator u x = _ at hx
    rw [hx]
    simp_rw [hG]
    unfold measureHeatConvolution
    calc
      _ = ∫ y, ∫ s in Ioo 0 t, spatialKernelCompose volume (K (t - s)) (L s) x y * u y := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => (integral_mul_const _ _).symm
      _ = _ := (integral_integral_swap (habs x)).symm
  · exact fun v => radialHeatConvolution_test_time_product hK hL htT hpq u hM hu v

end ArithCoh.Jorgenson.Degeneration.Spin
