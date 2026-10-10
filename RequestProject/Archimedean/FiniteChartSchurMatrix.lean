module

public import RequestProject.Archimedean.HeatKernelSchurOperator

/-! A finite matrix of literal plane Schur operators acts on the ordinary
finite product of plane L2 spaces. The norm estimate retains the cardinality
factor of the product's sup norm; no Hilbert-product isometry is assumed. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Archimedean

variable {I : Type*} [Fintype I]

def finiteChartSchurMatrix
    (S : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ)) :
    (I → Lp ℂ 2 (volume : Measure ℂ)) →L[ℂ] (I → Lp ℂ 2 (volume : Measure ℂ)) :=
  ContinuousLinearMap.pi (fun i => ∑ j : I,
    (S i j).operator.comp
      (ContinuousLinearMap.proj j : (I → Lp ℂ 2 (volume : Measure ℂ)) →L[ℂ] Lp ℂ 2 volume))

theorem finiteChartSchurMatrix_apply
    (S : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) (i : I) :
    finiteChartSchurMatrix S u i = ∑ j : I, (S i j).operator (u j) := by
  classical
  simp [finiteChartSchurMatrix]

theorem finiteChartSchurMatrix_norm_le
    (S : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i j, (S i j).rowConstant ≤ B)
    (hcol : ∀ i j, (S i j).columnConstant ≤ B) :
    ‖finiteChartSchurMatrix S‖ ≤ (Fintype.card I : ℝ) * B := by
  classical
  have hop (i j : I) : ‖(S i j).operator‖ ≤ B := by
    refine (S i j).operator_norm_le.trans ?_
    calc
      Real.sqrt ((S i j).rowConstant * (S i j).columnConstant) ≤ Real.sqrt (B * B) :=
        Real.sqrt_le_sqrt (mul_le_mul (hrow i j) (hcol i j) (S i j).columnConstant_nonneg hB)
      _ = B := Real.sqrt_mul_self hB
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg _) hB)
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) (norm_nonneg u))).mpr
  intro i
  rw [finiteChartSchurMatrix_apply]
  calc
    _ ≤ ∑ j : I, ‖(S i j).operator (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : I, B * ‖u‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact ((S i j).operator.le_opNorm (u j)).trans
        (mul_le_mul (hop i j) (norm_le_pi_norm u j) (norm_nonneg _) hB)
    _ = ((Fintype.card I : ℝ) * B) * ‖u‖ := by simp [mul_assoc]

private theorem planeLp_coe_finset_sum (s : Finset I) (u : I → Lp ℂ 2 (volume : Measure ℂ)) :
    ((∑ j ∈ s, u j : Lp ℂ 2 volume) : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j ∈ s, u j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Lp.coeFn_zero ℂ 2 (volume : Measure ℂ))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    filter_upwards [Lp.coeFn_add (u j) (∑ k ∈ s, u k), ih] with x hx hs
    simpa only [Pi.add_apply, hs] using hx

theorem finiteChartSchurMatrix_ae_eq_integral
    (S : I → I → L2SchurKernel (volume : Measure ℂ) (volume : Measure ℂ))
    (u : I → Lp ℂ 2 (volume : Measure ℂ)) (i : I) :
    (finiteChartSchurMatrix S u i : ℂ → ℂ) =ᵐ[volume]
      fun x => ∑ j : I, ∫ y : ℂ, (S i j).kernel x y * u j y := by
  classical
  rw [finiteChartSchurMatrix_apply]
  have he : ∀ᵐ x ∂volume, ∀ j : I,
      (S i j).operator (u j) x = ∫ y : ℂ, (S i j).kernel x y * u j y := by
    apply ae_all_iff.mpr
    intro j
    exact (S i j).coeFn_toL2 (u j)
  filter_upwards [planeLp_coe_finset_sum (Finset.univ : Finset I)
    (fun j => (S i j).operator (u j)), he] with x hsum hx
  exact hsum.trans (Finset.sum_congr rfl (fun j _ => hx j))

end ArithCoh.Archimedean
