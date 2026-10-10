module

public import RequestProject.Archimedean.HeatKernelConvolutionSchur
public import RequestProject.Archimedean.HeatKernelSchurConvolutionTests
public import RequestProject.Archimedean.HeatKernelSchurAlgebra
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! Finite chart convolution agrees with composition of the actual matrix
operators. Absolute products follow from the genuine entry mass envelopes;
only strong measurability of each acting composition is needed separately. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter

namespace ArithCoh.Archimedean

theorem schur_comp_apply_le_of_envelopes
    (E F : ℝ → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    {p q : ℝ → ℝ} {T t s : ℝ}
    (hE : MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (E τ).kernel) p T)
    (hF : MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (F τ).kernel) q T)
    (htT : t ≤ T) (hs : s ∈ Ioo 0 t) (u : (Lp ℂ 2 (volume : Measure ℂ))) :
    ‖(E (t - s)).operator ((F s).operator u)‖ ≤ (p (t - s) * q s) * ‖u‖ := by
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hτT : t - s ≤ T := (sub_le_self t hs.1.le).trans htT
  have hsT : s ≤ T := hs.2.le.trans htT
  have he := (E (t - s)).operator_norm_le_of_mass (hE.nonneg _ hτ hτT)
    (hE.row_mass _ hτ hτT) (hE.column_mass _ hτ hτT)
  have hf := (F s).operator_norm_le_of_mass (hF.nonneg _ hs.1 hsT)
    (hF.row_mass _ hs.1 hsT) (hF.column_mass _ hs.1 hsT)
  calc
    _ ≤ ‖(E (t - s)).operator‖ * ‖(F s).operator u‖ := (E (t - s)).operator.le_opNorm _
    _ ≤ p (t - s) * (q s * ‖u‖) := mul_le_mul he
      (((F s).operator.le_opNorm u).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg u)))
      (norm_nonneg _) (hE.nonneg _ hτ hτT)
    _ = _ := by ring

theorem finiteChartSchurMatrix_timeConvolution_operator
    {I : Type*} [Fintype I]
    (E F : ℝ → I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (G : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    {p q : ℝ → ℝ} {T t : ℝ}
    (hE : ∀ i k, MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (E τ i k).kernel) p T)
    (hF : ∀ k j, MeasureHeatKernelEnvelope (volume : Measure ℂ) (fun τ => (F τ k j).kernel) q T)
    (ht : 0 < t) (htT : t ≤ T)
    (hpq : IntegrableOn (fun s => p (t - s) * q s) (Ioo 0 t))
    (S : I → Set ℂ) (hS : ∀ i, IsCompact (S i))
    (hES : ∀ i k τ, 0 < τ → τ ≤ T → ∀ x ∉ S i, ∀ z, (E τ i k).kernel x z = 0)
    (hkernel : ∀ i j x y, (G i j).kernel x y =
      ∫ s in Ioo 0 t, ∑ k : I, ∫ z : ℂ, (E (t - s) i k).kernel x z * (F s k j).kernel z y)
    (hmeas : ∀ i k j (u : (Lp ℂ 2 (volume : Measure ℂ))), AEStronglyMeasurable
      (fun s => (E (t - s) i k).operator ((F s k j).operator u)) (volume.restrict (Ioo 0 t)))
    (u : I → (Lp ℂ 2 (volume : Measure ℂ))) :
    finiteChartSchurMatrix G u =
      ∫ s in Ioo 0 t, finiteChartSchurMatrix (E (t - s)) (finiteChartSchurMatrix (F s) u) := by
  classical
  let R (i k j : I) := measureHeatConvolutionSchurKernel (volume : Measure ℂ)
    (hE i k) (hF k j) htT hpq
  have hb (i k j : I) (v : (Lp ℂ 2 (volume : Measure ℂ))) : ∀ᵐ s ∂volume.restrict (Ioo 0 t),
      ‖(E (t - s) i k).operator ((F s k j).operator v)‖ ≤ (p (t - s) * q s) * ‖v‖ :=
    ae_restrict_of_forall_mem measurableSet_Ioo (fun s hs =>
      schur_comp_apply_le_of_envelopes (fun τ => E τ i k) (fun τ => F τ k j)
        (hE i k) (hF k j) htT hs v)
  have hi (i k j : I) (v : (Lp ℂ 2 (volume : Measure ℂ))) : IntegrableOn
      (fun s => (E (t - s) i k).operator ((F s k j).operator v)) (Ioo 0 t) :=
    (hpq.mul_const ‖v‖).mono' (hmeas i k j v) (hb i k j v)
  have hR (i k j : I) (v : (Lp ℂ 2 (volume : Measure ℂ))) :
      (R i k j).operator v = ∫ s in Ioo 0 t, (E (t - s) i k).operator ((F s k j).operator v) := by
    exact chartSchur_timeConvolution_operator_of_envelopes
      (fun τ => E τ i k) (fun τ => F τ k j) (R i k j)
      (hE i k) (hF k j) htT hpq (hS i) (hES i k)
      (fun _ _ => rfl) (hi i k j) (fun s => p (t - s) * q s) hpq (hb i k j) v
  have hG (i j : I) : (G i j).operator (u j) =
      ∫ s in Ioo 0 t, ∑ k : I, (E (t - s) i k).operator ((F s k j).operator (u j)) := by
    calc
      _ = ∑ k : I, (R i k j).operator (u j) := by
        apply L2SchurKernel.operator_eq_sum_of_kernel_sum
        intro x y
        rw [hkernel]
        exact integral_finset_sum _ (fun k _ =>
          integrableOn_measureHeatConvolution_time volume (hE i k) (hF k j) ht htT hpq x y)
      _ = _ := by
        simp_rw [hR]
        exact (integral_finset_sum _ (fun k _ => hi i k j (u j))).symm
  apply finiteChartSchurMatrix_timeIntegral (volume.restrict (Ioo 0 t))
    (fun s => E (t - s)) F G u hG
  · intro i j
    exact integrable_finset_sum _ (fun k _ => hi i k j (u j))
  · apply integrable_pi_iff.mpr
    intro i
    have hi' := integrable_finset_sum (Finset.univ : Finset I)
      (fun k _ => integrable_finset_sum (Finset.univ : Finset I) (fun j _ => hi i k j (u j)))
    simpa only [finiteChartSchurMatrix_apply, map_sum] using hi'

end ArithCoh.Archimedean
