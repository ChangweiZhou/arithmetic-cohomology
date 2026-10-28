module

public import RequestProject.Jorgenson.Degeneration.FayBPeriodLimits

/-! # Uniform first-order block asymptotics for actual cycle periods

The fixed exterior and full crossing-cycle estimates give an entrywise bound
by one constant times the actual plumbing parameter. No asymptotic of a
varying differential or matrix is an input.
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

omit [ChartedSpace ℂ X] in
theorem parameter_half_radius (j : ι ⊕ Unit) (n : ℕ) :
    ‖(N.parameter n).value‖ ≤ (N.fixed j).radius / 2 :=
  (commonParameter_good (fun k => (N.fixed k).sewingRegion) j n).1.le

theorem old_b_period_first_order (i : ι) (j : ι ⊕ Unit) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inl i) j -
        (P.oldB i).integral (N.data j).seed‖ ≤ C * ‖(N.parameter n).value‖ := by
  obtain ⟨C, hC, hb⟩ := (N.fixed j).exterior_chain_first_order N.first_chart N.second_chart
    hcharts hfirst hsecond (P.oldB i)
  refine ⟨C, hC, ?_⟩
  intro n
  exact hb (N.parameter n) (sequenceParameter_valid N.fixed j n).1
    (sequenceParameter_valid N.fixed j n).2 (N.parameter_half_radius j n)

theorem crossing_b_period_first_order (j : ι ⊕ Unit) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) j -
        (N.data j).residue * Complex.log (N.parameter n).value -
        (P.crossing.chain.integral (N.data j).seed +
          (-2 * (N.data j).residue * (Real.log r : ℂ) +
            regularCrossingLimit (N.fixed j).seedCoefficients r))‖ ≤
      C * ‖(N.parameter n).value‖ := by
  obtain ⟨C, hC, hb⟩ := (N.fixed j).crossingCyclePeriod_first_order N.first_chart N.second_chart
    hcharts hfirst hsecond P.crossing
  refine ⟨C, hC, ?_⟩
  intro n
  rw [N.bPeriodMatrix_crossing]
  exact hb (N.parameter n) (sequenceParameter_valid N.fixed j n).1
    (sequenceParameter_valid N.fixed j n).2 (N.parameter_half_radius j n)

def periodMainTerm (τ : ℂ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ
  | .inl i, .inl j => P.oldPeriodMatrix i j
  | .inl i, .inr _ => P.coupling i
  | .inr _, .inl j => P.coupling j
  | .inr _, .inr _ => Complex.log τ / (2 * Real.pi * Complex.I) + P.cornerConstant

theorem period_entry_first_order (i j : ι ⊕ Unit) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      ‖N.bPeriodMatrix P hcharts hfirst hsecond n i j -
        N.periodMainTerm P (N.parameter n).value i j‖ ≤ C * ‖(N.parameter n).value‖ := by
  cases i with
  | inl i =>
    cases j with
    | inl j => exact N.old_b_period_first_order P hcharts hfirst hsecond i (Sum.inl j)
    | inr j => cases j; exact N.old_b_period_first_order P hcharts hfirst hsecond i (Sum.inr ())
  | inr i =>
    cases i
    cases j with
    | inl j =>
      have hb := N.crossing_b_period_first_order P hcharts hfirst hsecond (Sum.inl j)
      have hres : (N.data (Sum.inl j)).residue = 0 := by rw [N.seedResidues]; simp
      simpa only [periodMainTerm, FixedBPeriodData.coupling, P.bilinearCoupling, hres,
        zero_mul, mul_zero, sub_zero, zero_add] using hb
    | inr j =>
      cases j
      obtain ⟨C, hC, hb⟩ := N.crossing_b_period_first_order P hcharts hfirst hsecond (Sum.inr ())
      refine ⟨C, hC, ?_⟩
      intro n
      have hres : (N.data (Sum.inr ())).residue = (2 * Real.pi * Complex.I : ℂ)⁻¹ := by
        rw [N.seedResidues]
        simp only [ite_true, one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have he :
          N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) (Sum.inr ()) -
            N.periodMainTerm P (N.parameter n).value (Sum.inr ()) (Sum.inr ()) =
          N.bPeriodMatrix P hcharts hfirst hsecond n (Sum.inr ()) (Sum.inr ()) -
            (N.data (Sum.inr ())).residue * Complex.log (N.parameter n).value - P.cornerConstant := by
        rw [periodMainTerm, hres]
        simp only [div_eq_mul_inv]
        ring
      rw [he]
      exact hb n

theorem period_matrix_uniform_first_order :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i j,
      ‖N.bPeriodMatrix P hcharts hfirst hsecond n i j -
        N.periodMainTerm P (N.parameter n).value i j‖ ≤ C * ‖(N.parameter n).value‖ := by
  choose C hC hb using (fun i j => N.period_entry_first_order P hcharts hfirst hsecond i j)
  let bound : ℝ := ∑ i, ∑ j, C i j
  have hbound : 0 ≤ bound := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hC i j))
  refine ⟨bound, hbound, ?_⟩
  intro n i j
  have hij : C i j ≤ bound :=
    (Finset.single_le_sum (fun k _ => hC i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hC k l)) (Finset.mem_univ i))
  exact (hb i j n).trans (mul_le_mul_of_nonneg_right hij (norm_nonneg _))

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
