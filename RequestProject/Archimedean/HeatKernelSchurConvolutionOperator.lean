module

public import RequestProject.Archimedean.HeatKernelSchurOperator
public import RequestProject.Archimedean.ChartL2KernelColumnIntegral
public import RequestProject.Archimedean.HeatKernelMassSupConvolution
public import RequestProject.Archimedean.FiniteChartSchurMatrix

/-! Literal kernel convolution and Bochner operator convolution agree by
absolute Fubini. The absolute-product premises are explicit; evaluation of
an L2 class is never treated as a bounded functional. Finite assembly uses
the original product of chart L2 spaces and its ordinary sup norm. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter

namespace ArithCoh.Archimedean

namespace L2SchurKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

theorem comp_ae_eq_spatial_integral (E F : L2SchurKernel μ μ) (u : Lp ℂ 2 μ)
    (habs : ∀ᵐ x ∂μ, Integrable
      (fun p : X × X => E.kernel x p.1 * F.kernel p.1 p.2 * u p.2) (μ.prod μ)) :
    (E.operator (F.operator u) : X → ℂ) =ᵐ[μ] fun x =>
      ∫ y, (∫ z, E.kernel x z * F.kernel z y ∂μ) * u y ∂μ := by
  have hE : (E.operator (F.operator u) : X → ℂ) =ᵐ[μ]
      fun x => ∫ z, E.kernel x z * F.operator u z ∂μ := E.coeFn_toL2 _
  have hF : (F.operator u : X → ℂ) =ᵐ[μ]
      fun z => ∫ y, F.kernel z y * u y ∂μ := F.coeFn_toL2 u
  filter_upwards [hE, habs] with x hx hi
  rw [hx]
  calc
    _ = ∫ z, ∫ y, E.kernel x z * F.kernel z y * u y ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with z hz
      rw [hz, ← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => (mul_assoc _ _ _).symm)
    _ = ∫ y, ∫ z, E.kernel x z * F.kernel z y * u y ∂μ ∂μ :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => integral_mul_const _ _)

end L2SchurKernel

/-- Time integration of a literal plane kernel agrees with the Bochner
integral of any actual L2 representatives of its time slices. -/
theorem chartSchur_timeIntegral_operator
    (ν : Measure ℝ) [SFinite ν]
    (K : ℝ → ℂ → ℂ → ℂ) (Q : ℝ → (Lp ℂ 2 (volume : Measure ℂ))) (G : L2SchurKernel (volume : Measure ℂ) volume)
    (u : (Lp ℂ 2 (volume : Measure ℂ)))
    (hkernel : ∀ x y, G.kernel x y = ∫ s, K s x y ∂ν)
    (hQ : Integrable Q ν)
    (hcol : ∀ᵐ s ∂ν, (Q s : ℂ → ℂ) =ᵐ[volume] fun x => ∫ y : ℂ, K s x y * u y)
    (habs : ∀ᵐ x ∂volume, Integrable (fun p : ℝ × ℂ => K p.1 x p.2 * u p.2) (ν.prod volume))
    (htest : ∀ v : (Lp ℂ 2 (volume : Measure ℂ)), Integrable
      (fun p : ℝ × ℂ => inner ℂ (v p.2) (∫ y : ℂ, K p.1 p.2 y * u y)) (ν.prod volume)) :
    G.operator u = ∫ s, Q s ∂ν := by
  symm
  apply chartL2_integral_columns_eq Q (fun s x => ∫ y : ℂ, K s x y * u y)
    (G.operator u) hQ hcol
  · exact habs.mono (fun x hx => hx.integral_prod_left)
  · have hg : (G.operator u : ℂ → ℂ) =ᵐ[volume]
        fun x => ∫ y : ℂ, G.kernel x y * u y := G.coeFn_toL2 u
    filter_upwards [hg, habs] with x hx hi
    rw [hx]
    calc
      _ = ∫ y : ℂ, ∫ s, K s x y * u y ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          change G.kernel x y * u y = ∫ s, K s x y * u y ∂ν
          rw [hkernel]
          exact (integral_mul_const _ _).symm)
      _ = _ := (integral_integral_swap hi).symm
  · exact htest

/-- The literal E*F kernel represents ∫E(t-s)(F(s)u), with every required
absolute spatial/time product recorded explicitly. -/
theorem chartSchur_timeConvolution_operator
    (E F : ℝ → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (G : L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ)) (t : ℝ) (u : (Lp ℂ 2 (volume : Measure ℂ)))
    (hkernel : ∀ x y, G.kernel x y =
      measureHeatConvolution (volume : Measure ℂ)
        (fun τ => (E τ).kernel) (fun τ => (F τ).kernel) t x y)
    (hQ : IntegrableOn (fun s => (E (t - s)).operator ((F s).operator u)) (Ioo 0 t))
    (hspatial : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ∀ᵐ x ∂volume,
      Integrable (fun p : ℂ × ℂ =>
        (E (t - s)).kernel x p.1 * (F s).kernel p.1 p.2 * u p.2)
        ((volume : Measure ℂ).prod volume))
    (htime : ∀ᵐ x ∂volume, Integrable (fun p : ℝ × ℂ =>
      (∫ z : ℂ, (E (t - p.1)).kernel x z * (F p.1).kernel z p.2) * u p.2)
        ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℂ)))
    (htest : ∀ v : (Lp ℂ 2 (volume : Measure ℂ)), Integrable (fun p : ℝ × ℂ =>
      inner ℂ (v p.2) (∫ y : ℂ,
        (∫ z : ℂ, (E (t - p.1)).kernel p.2 z * (F p.1).kernel z y) * u y))
        ((volume.restrict (Ioo 0 t)).prod (volume : Measure ℂ))) :
    G.operator u = ∫ s in Ioo 0 t, (E (t - s)).operator ((F s).operator u) := by
  apply chartSchur_timeIntegral_operator (volume.restrict (Ioo 0 t))
    (fun s x y => ∫ z : ℂ, (E (t - s)).kernel x z * (F s).kernel z y)
    (fun s => (E (t - s)).operator ((F s).operator u)) G u hkernel hQ
  · exact hspatial.mono (fun s hs => (E (t - s)).comp_ae_eq_spatial_integral (F s) u hs)
  · exact htime
  · exact htest

/-- Finite receiving/source sums assemble an entrywise time-convolution
identity in the ordinary chart product. -/
theorem finiteChartSchurMatrix_timeIntegral
    {I : Type*} [Fintype I]
    (ν : Measure ℝ) [SFinite ν]
    (E F : ℝ → I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (G : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (u : I → (Lp ℂ 2 (volume : Measure ℂ)))
    (hentry : ∀ i j, (G i j).operator (u j) = ∫ s,
      ∑ k : I, (E s i k).operator ((F s k j).operator (u j)) ∂ν)
    (hint : ∀ i j, Integrable
      (fun s => ∑ k : I, (E s i k).operator ((F s k j).operator (u j))) ν)
    (harray : Integrable
      (fun s => finiteChartSchurMatrix (E s) (finiteChartSchurMatrix (F s) u)) ν) :
    finiteChartSchurMatrix G u =
      ∫ s, finiteChartSchurMatrix (E s) (finiteChartSchurMatrix (F s) u) ∂ν := by
  classical
  funext i
  let ev := (ContinuousLinearMap.proj i : (I → (Lp ℂ 2 (volume : Measure ℂ))) →L[ℂ] (Lp ℂ 2 (volume : Measure ℂ)))
  have heval := ev.integral_comp_comm harray
  change _ = ev (∫ s, finiteChartSchurMatrix (E s) (finiteChartSchurMatrix (F s) u) ∂ν)
  rw [← heval, finiteChartSchurMatrix_apply]
  simp_rw [hentry]
  rw [← integral_finset_sum _ (fun j _ => hint i j)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => by
    change (∑ j : I, ∑ k : I, (E s i k).operator ((F s k j).operator (u j))) =
      finiteChartSchurMatrix (E s) (finiteChartSchurMatrix (F s) u) i
    rw [finiteChartSchurMatrix_apply]
    simp_rw [finiteChartSchurMatrix_apply, map_sum]
    exact Finset.sum_comm)

end ArithCoh.Archimedean
