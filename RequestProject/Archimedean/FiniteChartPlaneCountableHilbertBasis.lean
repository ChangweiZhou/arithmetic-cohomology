module

public import RequestProject.Archimedean.FiniteChartPlaneMeasure
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable Hilbert basis on the genuine counted-plane L2 carrier.
Countability is proved by disjoint open balls around orthonormal vectors;
separability comes from the actual countably generated product measure. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace

namespace ArithCoh.Archimedean

theorem complexOrthonormal_index_countable
    {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [SeparableSpace E] {v : ι → E} (hv : Orthonormal ℂ v) : Countable ι := by
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (v i) (1/2)) (Metric.ball (v j) (1/2))) := by
    intro i j hij
    apply Set.disjoint_left.2
    intro z hzi hzj
    have hi : dist z (v i) < 1/2 := hzi
    have hj : dist z (v j) < 1/2 := hzj
    have hdist : dist (v i) (v j) < 1 := by
      have ht := dist_triangle (v i) z (v j)
      rw [dist_comm (v i) z] at ht
      linarith
    have hs : ‖v i - v j‖^2 = 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij]
      norm_num
    rw [dist_eq_norm] at hdist
    have hn := norm_nonneg (v i - v j)
    nlinarith
  exact hd.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨v i, Metric.mem_ball_self (by norm_num)⟩)

theorem finiteChartPlane_hilbertBasis_index_countable
    (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 (finiteChartPlaneMeasure I))) : Countable ι := by
  letI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  exact complexOrthonormal_index_countable b.orthonormal

theorem exists_finiteChartPlane_countable_hilbertBasis
    (I : Type*) [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    ∃ (s : Set (Lp ℂ 2 (finiteChartPlaneMeasure I))),
      Countable s ∧ Nonempty (HilbertBasis s ℂ (Lp ℂ 2 (finiteChartPlaneMeasure I))) := by
  obtain ⟨s,b,hb⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (finiteChartPlaneMeasure I))
  exact ⟨s,finiteChartPlane_hilbertBasis_index_countable I b,⟨b⟩⟩

end ArithCoh.Archimedean
