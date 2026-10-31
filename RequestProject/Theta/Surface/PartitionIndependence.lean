module

public import RequestProject.Theta.Surface.Positivity
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# The area pairing does not depend on the partition of unity (milestone T3)

* `chartIntegral f g i ψ = ∫_{targetᵢ} ψ(chartᵢ⁻¹ z) fᵢ(z) conj gᵢ(z) dz`;
* `det_restrictScalars_toSpanSingleton`: multiplication by `c`, as an `ℝ`-linear map of `ℂ`, has
  determinant `|c|²`;
* `chartIntegral_change`: for `ψ` supported in the overlap of two charts, the two chart integrals
  agree (change of variables along the holomorphic transition: `|τ'|²` is the Jacobian, and
  `fᵢ conj gᵢ = |τ'|² (fⱼ conj gⱼ)∘τ`);
* **`formInner_indep`**: `formInner S P f g = formInner S Q f g` for any two chart partitions.
-/

@[expose] public noncomputable section

open Set Topology Complex MeasureTheory
open scoped ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

universe u

theorem det_restrictScalars_toSpanSingleton (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = Complex.normSq c := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_restrictScalars,
    LinearMap.det_restrictScalars, ← ContinuousLinearMap.det,
    ContinuousLinearMap.det_toSpanSingleton, Algebra.norm_complex_apply]

variable {M : Type u} [TopologicalSpace M] (S : FiniteHolAtlas M)

/-- The chart integral `∫_{targetᵢ} ψ(chartᵢ⁻¹ z) fᵢ(z) conj gᵢ(z) dz`. -/
def chartIntegral (f g : holForms S) (i : S.ι) (ψ : M → ℝ) : ℂ :=
  ∫ z in (S.chart i).target, ((ψ ((S.chart i).symm z) : ℝ) : ℂ) * f.1 i z * conj (g.1 i z)

theorem formInner_eq_sum_chartIntegral (P : ChartPartition S) (f g : holForms S) :
    letI := S.fintype
    formInner S P f g = ∑ i, chartIntegral S f g i (P.toPartitionOfUnity i) := by
  letI := S.fintype
  rw [formInner, finsum_eq_sum_of_fintype]
  rfl

theorem integrableOn_chartIntegrand [CompactSpace M] [T2Space M] (f g : holForms S) (i : S.ι)
    {ψ : M → ℝ} (hψc : Continuous ψ) (hψ : tsupport ψ ⊆ (S.chart i).source) :
    IntegrableOn (fun z => ((ψ ((S.chart i).symm z) : ℝ) : ℂ) * f.1 i z * conj (g.1 i z))
      (S.chart i).target := by
  set K := (S.chart i) '' tsupport ψ
  have hK : IsCompact K :=
    (isClosed_tsupport _).isCompact.image_of_continuousOn ((S.chart i).continuousOn.mono hψ)
  have hKT : K ⊆ (S.chart i).target := by
    rintro _ ⟨p, hp, rfl⟩
    exact (S.chart i).map_source (hψ hp)
  have hcont : ContinuousOn (fun z => ((ψ ((S.chart i).symm z) : ℝ) : ℂ) * f.1 i z *
      conj (g.1 i z)) (S.chart i).target :=
    ((continuous_ofReal.comp hψc).comp_continuousOn (S.chart i).continuousOn_symm).mul
      (f.2.1 i).continuousOn |>.mul (continuous_conj.comp_continuousOn (g.2.1 i).continuousOn)
  refine ((hcont.mono hKT).integrableOn_compact hK).of_forall_diff_eq_zero
    (S.chart i).open_target.measurableSet fun z hz => ?_
  have hnot : (S.chart i).symm z ∉ tsupport ψ := fun h =>
    hz.2 ⟨_, h, (S.chart i).right_inv hz.1⟩
  simp [image_eq_zero_of_notMem_tsupport hnot]

/-- **Change of chart** for the area integrand. -/
theorem chartIntegral_change (f g : holForms S) (i j : S.ι) {ψ : M → ℝ}
    (hψ : tsupport ψ ⊆ (S.chart i).source ∩ (S.chart j).source) :
    chartIntegral S f g i ψ = chartIntegral S f g j ψ := by
  set τ := transition S.chart i j
  have hzero : ∀ p, p ∉ (S.chart i).source ∩ (S.chart j).source → ψ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h => hp (hψ h)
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

/-- **The area pairing is independent of the chart partition.** -/
theorem formInner_indep [CompactSpace M] [T2Space M] (P Q : ChartPartition S)
    (f g : holForms S) : formInner S P f g = formInner S Q f g := by
  letI := S.fintype
  set ρ := P.toPartitionOfUnity
  set σ := Q.toPartitionOfUnity
  have hσ : ∀ p, ∑ j, σ j p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]; exact σ.sum_eq_one (mem_univ p)
  have hρ : ∀ p, ∑ i, ρ i p = 1 := fun p => by
    rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ p)
  have hsupp : ∀ i j, tsupport (fun p => ρ i p * σ j p) ⊆
      (S.chart i).source ∩ (S.chart j).source := fun i j =>
    subset_inter ((tsupport_mul_subset_left).trans (P.subordinate i))
      ((tsupport_mul_subset_right).trans (Q.subordinate j))
  have hcont : ∀ i j, Continuous fun p => ρ i p * σ j p := fun i j =>
    (ρ i).continuous.mul (σ j).continuous
  -- splitting a chart integral along a finite sum of cut-offs
  have hsplit : ∀ (k : S.ι) (ψ : S.ι → M → ℝ), (∀ l, Continuous (ψ l)) →
      (∀ l, tsupport (ψ l) ⊆ (S.chart k).source) →
      chartIntegral S f g k (fun p => ∑ l, ψ l p) = ∑ l, chartIntegral S f g k (ψ l) := by
    intro k ψ hc hs
    unfold chartIntegral
    rw [← integral_finset_sum _ fun l _ => integrableOn_chartIntegrand S f g k (hc l) (hs l)]
    congr 1
    funext z
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
  have hP : formInner S P f g = ∑ i, ∑ j, chartIntegral S f g i (fun p => ρ i p * σ j p) := by
    rw [formInner_eq_sum_chartIntegral]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsplit i _ (hcont i) fun j => (hsupp i j).trans inter_subset_left]
    congr 1
    funext p
    rw [← Finset.mul_sum, hσ, mul_one]
  have hQ : formInner S Q f g = ∑ j, ∑ i, chartIntegral S f g j (fun p => ρ i p * σ j p) := by
    rw [formInner_eq_sum_chartIntegral]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsplit j _ (fun i => hcont i j) fun i => (hsupp i j).trans inter_subset_right]
    congr 1
    funext p
    rw [← Finset.sum_mul, hρ, one_mul]
  rw [hP, hQ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact chartIntegral_change S f g i j (hsupp i j)

end ArithCoh.Theta
