module

public import RequestProject.Theta.Surface.WedgeIntegral

/-!
# Route D (part (a)): the wedge integral with weights

**`wedge_weight_eq`** (a `formWedge` analogue of `formInner_indep`): for continuous weights
`θ i` supported in the chart domains whose sum is `1` wherever the density of `α ∧ β` is nonzero,
`Σᵢ ∫ θᵢ (α ∧ β)ᵢ = ∫ α ∧ β` (`formWedge` for any chart partition). The proof is the double
partition argument with the chart change `cw_chart_change`. In particular `formWedge` does not
depend on the partition (`formWedge_indep`).
-/

@[expose] public noncomputable section

open Set MeasureTheory

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- **The wedge integral with weights.** -/
theorem wedge_weight_eq [CompactSpace M] [T2Space M] (P : ChartPartition S)
    (θ : S.ι → M → ℝ) (hθc : ∀ i, Continuous (θ i))
    (hθs : ∀ i, tsupport (θ i) ⊆ (S.chart i).source) (α β : SmoothRealForm S)
    (hone : ∀ k, ∀ z ∈ (S.chart k).target, cw (α.coeff k z) (β.coeff k z) ≠ 0 →
      ∑ i ∈ @Finset.univ _ S.fintype, θ i ((S.chart k).symm z) = 1) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      θ i ((S.chart i).symm z) * cw (α.coeff i z) (β.coeff i z) = formWedge S P α β := by
  letI := S.fintype
  set ρ := P.toPartitionOfUnity
  have hρ1 : ∀ p, ∑ j, ρ j p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ p)
  set σ : S.ι → ℂ → ℝ := fun k z => cw (α.coeff k z) (β.coeff k z) with hσ
  set H : S.ι → S.ι → S.ι → ℂ → ℝ := fun i j k z =>
    θ i ((S.chart k).symm z) * ρ j ((S.chart k).symm z) * σ k z with hH
  have hcont : ∀ i j k, ContinuousOn (H i j k) (S.chart k).target := fun i j k =>
    (((hθc i).comp_continuousOn (S.chart k).continuousOn_symm).mul
      ((ρ j).continuous.comp_continuousOn (S.chart k).continuousOn_symm)).mul
      (continuousOn_cw (α.smooth k).continuousOn (β.smooth k).continuousOn)
  have hintI : ∀ i j, IntegrableOn (H i j i) (S.chart i).target := fun i j =>
    integrableOn_target_of_vanish i (hcont i j i) (isClosed_tsupport _).isCompact (hθs i)
      fun z _ hz => by simp only [hH, image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hintJ : ∀ i j, IntegrableOn (H i j j) (S.chart j).target := fun i j =>
    integrableOn_target_of_vanish j (hcont i j j) (isClosed_tsupport _).isCompact
      (P.subordinate j)
      fun z _ hz => by
        have h0 : ρ j ((S.chart j).symm z) = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [hH, h0, mul_zero, zero_mul]
  have hL : ∀ i, ∫ z in (S.chart i).target, θ i ((S.chart i).symm z) * σ i z =
      ∑ j, ∫ z in (S.chart i).target, H i j i z := by
    intro i
    rw [← integral_finset_sum _ fun j _ => hintI i j]
    refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
    simp only [hH]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hρ1, mul_one]
  have hR : ∀ j, ∫ z in (S.chart j).target, ρ j ((S.chart j).symm z) * σ j z =
      ∑ i, ∫ z in (S.chart j).target, H i j j z := by
    intro j
    rw [← integral_finset_sum _ fun i _ => hintJ i j]
    refine setIntegral_congr_fun (S.chart j).open_target.measurableSet fun z hz => ?_
    simp only [hH]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    by_cases h0 : σ j z = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [hone j z hz h0, one_mul]
  have hchange : ∀ i j, ∫ z in (S.chart i).target, H i j i z =
      ∫ w in (S.chart j).target, H i j j w := by
    intro i j
    refine setIntegral_density_change (fun k z => H i j k z) i j (fun z hz => ?_)
      (fun z _ hz => ?_) (fun w _ hw => ?_)
    · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
        (S.chart j).left_inv hz.2
      simp only [hH, hσ]
      rw [cw_chart_change α β i j hz, hp]
      ring
    · simp only [hH]
      rw [image_eq_zero_of_notMem_tsupport fun h => hz (P.subordinate j h), mul_zero, zero_mul]
    · simp only [hH]
      rw [image_eq_zero_of_notMem_tsupport fun h => hw (hθs i h), zero_mul, zero_mul]
  unfold formWedge
  rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun j _ => hR j,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hchange i j

/-- **`formWedge` does not depend on the chart partition.** -/
theorem formWedge_indep [CompactSpace M] [T2Space M] (P Q : ChartPartition S)
    (α β : SmoothRealForm S) : formWedge S P α β = formWedge S Q α β := by
  letI := S.fintype
  refine Eq.trans ?_ (wedge_weight_eq Q (fun i => P.toPartitionOfUnity i)
    (fun i => (P.toPartitionOfUnity i).continuous) P.subordinate α β fun k z _ _ => ?_)
  · rfl
  · rw [← finsum_eq_sum_of_fintype]; exact P.toPartitionOfUnity.sum_eq_one (mem_univ _)

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
