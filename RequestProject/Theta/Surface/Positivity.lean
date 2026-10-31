module

public import RequestProject.Theta.Core.Marking
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Positivity of the area pairing (milestone T3)

For a compact Hausdorff `M` with a finite holomorphic atlas `S`:

* `exists_chartPartition`: chart partitions of unity exist;
* `formInner_self`: `⟨ω, ω⟩ = Σᵢ ∫_{targetᵢ} ρᵢ |ωᵢ|²`, a real number
  (`chartDensity S P ω i z = ρᵢ(chart⁻¹ z) |ωᵢ(z)|²`);
* `integrableOn_chartDensity`: each density is integrable on its chart target (the support of
  `ρᵢ` is compact and lies in the chart source);
* `formInnerSelfReal_nonneg`, `formInnerSelfReal_pos` (`ω ≠ 0`), and
  `eq_zero_of_formInner_self_eq_zero`: the pairing is positive definite.
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- Chart partitions of unity exist on a compact Hausdorff surface. -/
theorem exists_chartPartition [CompactSpace M] [T2Space M] : Nonempty (ChartPartition S) := by
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate (X := M) (s := univ) isClosed_univ
    (fun i => (S.chart i).source) (fun i => (S.chart i).open_source) (fun p _ => by
      obtain ⟨i, hi⟩ := S.cover p
      exact mem_iUnion.2 ⟨i, hi⟩)
  exact ⟨⟨f, hf⟩⟩

/-- The density `ρᵢ(chart⁻¹ z) |ωᵢ(z)|²` of `⟨ω, ω⟩` in the chart `i`. -/
def chartDensity (P : ChartPartition S) (f : holForms S) (i : S.ι) (z : ℂ) : ℝ :=
  P.toPartitionOfUnity i ((S.chart i).symm z) * ‖f.1 i z‖ ^ 2

/-- The real number `Σᵢ ∫ ρᵢ |ωᵢ|²`. -/
def formInnerSelfReal (P : ChartPartition S) (f : holForms S) : ℝ :=
  ∑ᶠ i, ∫ z in (S.chart i).target, chartDensity S P f i z

theorem chartDensity_nonneg (P : ChartPartition S) (f : holForms S) (i : S.ι) (z : ℂ) :
    0 ≤ chartDensity S P f i z :=
  mul_nonneg (P.toPartitionOfUnity.nonneg i _) (sq_nonneg _)

theorem ofReal_mul_mul_conj (a : ℝ) (w : ℂ) : (a : ℂ) * w * conj w = ((a * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- `⟨ω, ω⟩` is the real number `Σᵢ ∫ ρᵢ |ωᵢ|²`. -/
theorem formInner_self (P : ChartPartition S) (f : holForms S) :
    formInner S P f f = (formInnerSelfReal S P f : ℂ) := by
  letI := S.fintype
  rw [formInner, formInnerSelfReal, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [ofReal_mul_mul_conj]
  exact integral_ofReal

theorem continuousOn_chartDensity (P : ChartPartition S) (f : holForms S) (i : S.ι) :
    ContinuousOn (chartDensity S P f i) (S.chart i).target :=
  ((P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm).mul
    ((f.2.1 i).continuousOn.norm.pow 2)

theorem integrableOn_chartDensity [CompactSpace M] [T2Space M] (P : ChartPartition S)
    (f : holForms S) (i : S.ι) :
    IntegrableOn (chartDensity S P f i) (S.chart i).target := by
  set K := (S.chart i) '' tsupport (P.toPartitionOfUnity i)
  have hsub : tsupport (P.toPartitionOfUnity i) ⊆ (S.chart i).source := P.subordinate i
  have hK : IsCompact K :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((S.chart i).continuousOn.mono hsub)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hsub hp)
  have hint : IntegrableOn (chartDensity S P f i) K :=
    ((continuousOn_chartDensity S P f i).mono hKT).integrableOn_compact hK
  refine hint.of_forall_diff_eq_zero (S.chart i).open_target.measurableSet fun z hz => ?_
  have hnot : (S.chart i).symm z ∉ tsupport (P.toPartitionOfUnity i) := by
    intro h
    apply hz.2
    exact ⟨_, h, (S.chart i).right_inv hz.1⟩
  simp [chartDensity, image_eq_zero_of_notMem_tsupport hnot]

theorem setIntegral_chartDensity_nonneg (P : ChartPartition S) (f : holForms S) (i : S.ι) :
    0 ≤ ∫ z in (S.chart i).target, chartDensity S P f i z :=
  setIntegral_nonneg (S.chart i).open_target.measurableSet fun z _ =>
    chartDensity_nonneg S P f i z

theorem formInnerSelfReal_nonneg (P : ChartPartition S) (f : holForms S) :
    0 ≤ formInnerSelfReal S P f := by
  letI := S.fintype
  rw [formInnerSelfReal, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun i _ => setIntegral_chartDensity_nonneg S P f i

/-- A non-zero holomorphic form is non-zero in some chart where the partition is positive. -/
theorem exists_chartDensity_pos (P : ChartPartition S) {f : holForms S} (hf : f ≠ 0) :
    ∃ i, ∃ z ∈ (S.chart i).target, 0 < chartDensity S P f i z := by
  letI := S.fintype
  have : ∃ j z, f.1 j z ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (Subtype.ext (funext fun j => funext fun z => h j z))
  obtain ⟨j, z, hz⟩ := this
  have hzT : z ∈ (S.chart j).target := by
    by_contra h
    exact hz (f.2.2.1 j z h)
  set p := (S.chart j).symm z
  have hsum := P.toPartitionOfUnity.sum_eq_one (mem_univ p)
  rw [finsum_eq_sum_of_fintype] at hsum
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, P.toPartitionOfUnity i p ≠ 0 := by
    by_contra h
    push_neg at h
    rw [Finset.sum_eq_zero h] at hsum
    exact zero_ne_one hsum
  have hip : 0 < P.toPartitionOfUnity i p :=
    lt_of_le_of_ne (P.toPartitionOfUnity.nonneg i p) (Ne.symm hi)
  have hps : p ∈ (S.chart i).source := P.subordinate i (subset_tsupport _ (by exact hi))
  have hsrc : z ∈ (transition S.chart j i).source := ⟨hzT, hps⟩
  have hco := f.2.2.2 j i z hsrc
  have htr : transition S.chart j i z = S.chart i p := rfl
  rw [htr] at hco
  have hne : f.1 i (S.chart i p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hco
    exact hz hco
  refine ⟨i, S.chart i p, (S.chart i).map_source hps, ?_⟩
  rw [chartDensity, (S.chart i).left_inv hps]
  exact mul_pos hip (pow_pos (norm_pos_iff.2 hne) 2)

/-- **Positivity**: `⟨ω, ω⟩ > 0` for a non-zero holomorphic form. -/
theorem formInnerSelfReal_pos [CompactSpace M] [T2Space M] (P : ChartPartition S)
    {f : holForms S} (hf : f ≠ 0) : 0 < formInnerSelfReal S P f := by
  letI := S.fintype
  obtain ⟨i, z₀, hz₀, hpos⟩ := exists_chartDensity_pos S P hf
  rw [formInnerSelfReal, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos' (fun j _ => setIntegral_chartDensity_nonneg S P f j)
    ⟨i, Finset.mem_univ _, ?_⟩
  have hcont := continuousOn_chartDensity S P f i
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun z => chartDensity_nonneg S P f i z)
    (integrableOn_chartDensity S P f i)]
  set U := (S.chart i).target ∩ chartDensity S P f i ⁻¹' Ioi 0
  have hU : IsOpen U := hcont.isOpen_inter_preimage (S.chart i).open_target isOpen_Ioi
  have hUpos : 0 < volume U := hU.measure_pos volume ⟨z₀, hz₀, hpos⟩
  refine hUpos.trans_le (measure_mono fun z hz => ⟨?_, hz.1⟩)
  exact (ne_of_gt hz.2 : chartDensity S P f i z ≠ 0)

/-- The area pairing is definite. -/
theorem eq_zero_of_formInner_self_eq_zero [CompactSpace M] [T2Space M] (P : ChartPartition S)
    {f : holForms S} (h : formInner S P f f = 0) : f = 0 := by
  by_contra hf
  have hpos := formInnerSelfReal_pos S P hf
  rw [formInner_self, Complex.ofReal_eq_zero] at h
  exact hpos.ne' h

end ArithCoh.Theta
