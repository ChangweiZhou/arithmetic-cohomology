module

public import RequestProject.Theta.Surface.PartitionIndependence

/-!
# Collapsing the area pairing onto a measurable chart decomposition

For a finite holomorphic atlas `S` on a compact Hausdorff surface `M`, suppose `M` is cut into
finitely many pieces `E a = (chart (j a))⁻¹(R a)`, each given by a measurable region `R a` of one
chart target, such that every point of `M` lies in exactly one piece. Then for every chart
partition the area pairing is the sum of the plain chart integrals over the regions:

  `formInner S P f g = Σₐ ∫_{R a} f_{j a} conj g_{j a}`   (`formInner_eq_sum_regions`).

The chart change is the measurable version of `chartIntegral_change`
(`chartIntegral_change_of_zero`: only vanishing of the cut-off off the overlap is used).
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Area

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- **Measurable change of chart** for the area integrand: only the vanishing of the cut-off off
the overlap of the two chart sources is needed. -/
theorem chartIntegral_change_of_zero (f g : holForms S) (i j : S.ι) {ψ : M → ℝ}
    (hzero : ∀ p, p ∉ (S.chart i).source ∩ (S.chart j).source → ψ p = 0) :
    chartIntegral S f g i ψ = chartIntegral S f g j ψ := by
  set τ := transition S.chart i j
  have hUi : τ.source ⊆ (S.chart i).target := fun z hz => hz.1
  have hVj : τ.target ⊆ (S.chart j).target := fun w hw => hw.1
  unfold chartIntegral
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart i).open_target.measurableSet hUi
      (fun z hz => by
        rw [hzero ((S.chart i).symm z) (fun h => hz.2 ⟨hz.1, h.2⟩)]; simp),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart j).open_target.measurableSet hVj
      (fun w hw => by
        rw [hzero ((S.chart j).symm w) (fun h => hw.2 ⟨hw.1, h.1⟩)]; simp),
    ← τ.image_source_eq_target]
  have hderiv : ∀ z ∈ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) τ.source z :=
    fun z hz => ((transition_hasDerivAt S.chart S.holo i j hz).hasFDerivAt.restrictScalars ℝ
      |>.hasFDerivWithinAt)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume τ.open_source.measurableSet hderiv
    τ.injOn]
  refine setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (Complex.normSq_nonneg _)]
  have hp : (S.chart j).symm (τ z) = (S.chart i).symm z := (S.chart j).left_inv hz.2
  rw [hp, f.2.2.2 i j z hz, g.2.2.2 i j z hz, canonicalCocycle_coeff_of_mem S hz, map_mul,
    Complex.real_smul, Complex.normSq_eq_conj_mul_self]
  ring

/-- The piece of `M` cut out by a region `R` of chart `j`. -/
def piece (j : S.ι) (R : Set ℂ) : Set M := {p | p ∈ (S.chart j).source ∧ S.chart j p ∈ R}

/-- The points of chart `i` whose image lies in the piece `(j, R)`. -/
theorem measurableSet_pull {j : S.ι} {R : Set ℂ} (hR : MeasurableSet R) (i : S.ι) :
    MeasurableSet ((S.chart i).target ∩ (S.chart i).symm ⁻¹' piece S j R) := by
  classical
  set T := (S.chart i).symm.trans (S.chart j)
  have hs : MeasurableSet T.source := T.open_source.measurableSet
  have hm : Measurable (T.source.piecewise T (fun _ => (0 : ℂ))) :=
    T.continuousOn.measurable_piecewise continuousOn_const hs
  have e : (S.chart i).target ∩ (S.chart i).symm ⁻¹' piece S j R =
      T.source ∩ (T.source.piecewise T (fun _ => (0 : ℂ))) ⁻¹' R := by
    ext z
    simp only [mem_inter_iff, mem_preimage, piece, mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hT : z ∈ T.source := by
        rw [OpenPartialHomeomorph.trans_source]; exact ⟨by simpa using h1, h2⟩
      refine ⟨hT, ?_⟩
      rw [Set.piecewise_eq_of_mem _ _ _ hT]; exact h3
    · rintro ⟨h1, h2⟩
      rw [Set.piecewise_eq_of_mem _ _ _ h1] at h2
      rw [OpenPartialHomeomorph.trans_source] at h1
      exact ⟨by simpa using h1.1, h1.2, h2⟩
  rw [e]
  exact hs.inter (hm hR)

variable [CompactSpace M] [T2Space M]

/-- **The area pairing over a measurable chart decomposition.** If every point of `M` lies in
exactly one piece `(chart (j a))⁻¹(R a)`, `R a ⊆ target (j a)` measurable, then
`formInner S P f g = Σₐ ∫_{R a} f_{j a} conj g_{j a}` for every chart partition `P`. -/
theorem formInner_eq_sum_regions (P : ChartPartition S) (f g : holForms S)
    {α : Type*} [Fintype α] (j : α → S.ι) (R : α → Set ℂ)
    (hR : ∀ a, MeasurableSet (R a)) (hRt : ∀ a, R a ⊆ (S.chart (j a)).target)
    (hint : ∀ a, IntegrableOn (fun z => f.1 (j a) z * conj (g.1 (j a) z)) (R a))
    (hpart : ∀ p : M, ∃! a, p ∈ piece S (j a) (R a)) :
    formInner S P f g = ∑ a, ∫ z in R a, f.1 (j a) z * conj (g.1 (j a) z) := by
  classical
  letI := S.fintype
  set ρ := P.toPartitionOfUnity
  set ind : α → M → ℝ := fun a => (piece S (j a) (R a)).indicator 1
  have hsum : ∀ p, ∑ a, ind a p = 1 := by
    intro p
    obtain ⟨a₀, ha₀, huniq⟩ := hpart p
    rw [Finset.sum_eq_single a₀]
    · simp [ind, indicator_of_mem ha₀]
    · intro b _ hb
      simp only [ind]
      rw [indicator_of_notMem (fun h => hb (huniq b h))]
    · simp
  have hρ : ∀ p, ∑ i, ρ i p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ p)
  have hρz : ∀ i p, p ∉ (S.chart i).source → ρ i p = 0 := fun i p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hp (P.subordinate i h)
  -- step 1: split each chart integral along the pieces
  have hsplit : ∀ i, chartIntegral S f g i (ρ i) =
      ∑ a, chartIntegral S f g i (fun p => ρ i p * ind a p) := by
    intro i
    have hbase := integrableOn_chartIntegrand S f g i (ρ i).continuous (P.subordinate i)
    unfold chartIntegral
    rw [← integral_finset_sum]
    · refine setIntegral_congr_fun (S.chart i).open_target.measurableSet fun z _ => ?_
      simp only
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      push_cast
      rw [← Finset.mul_sum]
      exact_mod_cast (by rw [hsum, mul_one] : ρ i ((S.chart i).symm z) =
        ρ i ((S.chart i).symm z) * ∑ a, ind a ((S.chart i).symm z))
    · intro a _
      have hm := measurableSet_pull S (j := j a) (hR a) i
      refine (hbase.indicator hm).congr_fun (fun z hz => ?_)
        (S.chart i).open_target.measurableSet
      by_cases hp : (S.chart i).symm z ∈ piece S (j a) (R a)
      · rw [indicator_of_mem (show z ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' piece S (j a) (R a)
          from ⟨hz, hp⟩)]
        simp [ind, indicator_of_mem hp]
      · rw [indicator_of_notMem (fun h => hp h.2)]
        simp [ind, indicator_of_notMem hp]
  -- step 2: move each piece to its own chart
  have hmove : ∀ i a, chartIntegral S f g i (fun p => ρ i p * ind a p) =
      chartIntegral S f g (j a) (fun p => ρ i p * ind a p) := by
    intro i a
    apply chartIntegral_change_of_zero
    intro p hp
    by_cases hi : p ∈ (S.chart i).source
    · have hj : p ∉ piece S (j a) (R a) := fun h => hp ⟨hi, h.1⟩
      simp [ind, indicator_of_notMem hj]
    · simp [hρz i p hi]
  -- step 3: in its own chart, the piece is the region
  have hown : ∀ i a, chartIntegral S f g (j a) (fun p => ρ i p * ind a p) =
      ∫ z in R a, ((ρ i ((S.chart (j a)).symm z) : ℝ) : ℂ) *
        (f.1 (j a) z * conj (g.1 (j a) z)) := by
    intro i a
    unfold chartIntegral
    have hRt' := hRt a
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart (j a)).open_target.measurableSet
      hRt' (fun z hz => by
      have hp : (S.chart (j a)).symm z ∉ piece S (j a) (R a) := by
        rintro ⟨-, h⟩
        rw [(S.chart (j a)).right_inv hz.1] at h
        exact hz.2 h
      simp [ind, indicator_of_notMem hp])]
    refine setIntegral_congr_fun (hR a) fun z hz => ?_
    have hp : (S.chart (j a)).symm z ∈ piece S (j a) (R a) := by
      refine ⟨(S.chart (j a)).map_target (hRt' hz), ?_⟩
      rw [(S.chart (j a)).right_inv (hRt' hz)]; exact hz
    simp only [ind, indicator_of_mem hp, Pi.one_apply, mul_one]
    ring
  -- step 4: sum the partition
  have hcol : ∀ a, ∑ i, ∫ z in R a, ((ρ i ((S.chart (j a)).symm z) : ℝ) : ℂ) *
      (f.1 (j a) z * conj (g.1 (j a) z)) = ∫ z in R a, f.1 (j a) z * conj (g.1 (j a) z) := by
    intro a
    rw [← integral_finset_sum]
    · refine setIntegral_congr_fun (hR a) fun z _ => ?_
      rw [← Finset.sum_mul]
      have : (∑ i, ((ρ i ((S.chart (j a)).symm z) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hρ]; simp
      rw [this, one_mul]
    · intro i _
      refine (hint a).bdd_mul (c := 1) ?_ ?_
      · exact (((continuous_ofReal.comp (ρ i).continuous).comp_continuousOn
          (S.chart (j a)).continuousOn_symm).mono (hRt a)).aestronglyMeasurable (hR a)
      · refine ae_of_all _ fun z => ?_
        simp only [Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg (ρ.nonneg i _)]
        exact ρ.le_one i _
  rw [formInner_eq_sum_chartIntegral]
  rw [Finset.sum_congr rfl fun i _ => hsplit i]
  simp_rw [hmove, hown]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => hcol a

end ArithCoh.Jorgenson.Degeneration.PairZero.Area
