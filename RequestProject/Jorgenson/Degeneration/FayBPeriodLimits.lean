module

public import RequestProject.Jorgenson.Degeneration.FayBPeriodMatrix

/-! # Derived block limits for the actual B-period matrix

The old-cycle limits are actual exterior integrals. The new row and corner
are the previously proved full crossing-cycle integrals, with the fixed
Riemann-bilinear identity identifying the two coupling constants.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
variable (P : FixedBPeriodData N r hr hr1)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

theorem old_b_period_tendsto (i : ι) (j : ι ⊕ Unit) :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inl i) j)
      atTop (𝓝 ((P.oldB i).integral (N.data j).seed)) :=
  differentialSequence_exterior_chain_limit N.fixed N.first_chart N.second_chart
    hcharts hfirst hsecond j (P.oldB i)

theorem crossing_b_period_log_tendsto (j : ι ⊕ Unit) :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) j -
      (N.data j).residue * Complex.log (N.parameter n).value) atTop
      (𝓝 (P.crossing.chain.integral (N.data j).seed +
        (-2 * (N.data j).residue * (Real.log r : ℂ) +
          regularCrossingLimit (N.fixed j).seedCoefficients r))) := by
  have h := (N.fixed j).crossingCyclePeriod_log_limit N.first_chart N.second_chart
    hcharts hfirst hsecond P.crossing (sequenceParameter N.fixed)
    (fun n => (sequenceParameter_valid N.fixed j n).1)
    (fun n => (sequenceParameter_valid N.fixed j n).2) (sequenceParameter_tendsto N.fixed)
  apply h.congr
  intro n
  rw [N.bPeriodMatrix_crossing P hcharts hfirst hsecond n j]
  rfl

theorem bPeriodMatrix_top_limit (i j : ι) :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inl i) (Sum.inl j))
      atTop (𝓝 (P.oldPeriodMatrix i j)) :=
  N.old_b_period_tendsto P hcharts hfirst hsecond i (Sum.inl j)

theorem bPeriodMatrix_col_limit (i : ι) :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inl i) (Sum.inr ()))
      atTop (𝓝 (P.coupling i)) :=
  N.old_b_period_tendsto P hcharts hfirst hsecond i (Sum.inr ())

theorem bPeriodMatrix_row_limit (i : ι) :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) (Sum.inl i))
      atTop (𝓝 (P.coupling i)) := by
  have h := N.crossing_b_period_log_tendsto P hcharts hfirst hsecond (Sum.inl i)
  have hres : (N.data (Sum.inl i)).residue = 0 := by
    rw [N.seedResidues]
    simp
  rw [FixedBPeriodData.coupling, P.bilinearCoupling]
  simpa only [hres, zero_mul, mul_zero, sub_zero, zero_add] using h

theorem bPeriodMatrix_corner_limit :
    Tendsto (fun n => N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) (Sum.inr ()) -
      Complex.log (N.parameter n).value / (2 * Real.pi * Complex.I)) atTop
      (𝓝 P.cornerConstant) := by
  have h := N.crossing_b_period_log_tendsto P hcharts hfirst hsecond (Sum.inr ())
  have hres : (N.data (Sum.inr ())).residue = (2 * Real.pi * Complex.I : ℂ)⁻¹ := by
    rw [N.seedResidues]
    simp only [ite_true, one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply h.congr
  intro n
  rw [hres]
  simp only [div_eq_mul_inv, mul_comm]

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
