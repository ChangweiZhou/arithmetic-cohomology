module

public import RequestProject.Theta.Surface.ChordTheta
public import RequestProject.Theta.Surface.LoopIntersection

/-!
# The pairing of `J = Im(dFs/Fs)` with holomorphic forms

* `setIntegral_density_change_complex`: change of chart for complex 2-form densities.
* `thetaK_integral`: `Σ_j ∫ ρ_j · thetaK k j · g_j = π (b−a) ∫₀¹ g(segPt)` (one chord; `integral_segTheta_mul`).
* `chordPeriodL Γ`: the holomorphic period functional of the chord loop, `Σ_k (b_k − a_k) ∫₀¹ g(segPt)`.
* **`formWedge_Jform`**: under the Hodge input, `∫_M J ∧ Re(g dz) = 2π Re (chordPeriod Γ g)`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] {S : FiniteHolAtlas M}

/-- Change of chart for complex 2-form densities. -/
theorem setIntegral_density_change_complex (i j : S.ι) (h₁ h₂ : ℂ → ℂ)
    (hcoc : ∀ z ∈ (transition S.chart i j).source,
      h₁ z = (normSq (deriv (transition S.chart i j) z) : ℂ) * h₂ (transition S.chart i j z))
    (hi : ∀ z ∈ (S.chart i).target, (S.chart i).symm z ∉ (S.chart j).source → h₁ z = 0)
    (hj : ∀ w ∈ (S.chart j).target, (S.chart j).symm w ∉ (S.chart i).source → h₂ w = 0) :
    ∫ z in (S.chart i).target, h₁ z = ∫ w in (S.chart j).target, h₂ w := by
  set τ := transition S.chart i j
  have hUi : τ.source ⊆ (S.chart i).target := fun z hz => hz.1
  have hVj : τ.target ⊆ (S.chart j).target := fun w hw => hw.1
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart i).open_target.measurableSet hUi
      (fun z hz => hi z hz.1 (fun h => hz.2 ⟨hz.1, h⟩)),
    setIntegral_eq_of_subset_of_forall_diff_eq_zero (S.chart j).open_target.measurableSet hVj
      (fun w hw => hj w hw.1 (fun h => hw.2 ⟨hw.1, h⟩)),
    ← τ.image_source_eq_target]
  have hderiv : ∀ z ∈ τ.source, HasFDerivWithinAt τ
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv τ z)).restrictScalars ℝ) τ.source z :=
    fun z hz => ((transition_hasDerivAt S.chart S.holo i j hz).hasFDerivAt.restrictScalars ℝ
      |>.hasFDerivWithinAt)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume τ.open_source.measurableSet hderiv
    τ.injOn]
  refine setIntegral_congr_fun τ.open_source.measurableSet fun z hz => ?_
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (Complex.normSq_nonneg _), hcoc z hz,
    Complex.real_smul]

theorem localDbar_chi_eq_zero_of_notMem {a b : ℂ} (c : SegCutoff a b) {u : ℂ}
    (hu : u ∉ tsupport c.χ) : localDbar (fun w => (c.χ w : ℂ)) u = 0 := by
  have hev : (fun w => (c.χ w : ℂ)) =ᶠ[𝓝 u] fun _ => (0 : ℂ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hu] with w hw
    simp [hw]
  rw [localDbar, hev.fderiv_eq]
  simp

theorem segTheta_eq_zero_of_notMem {a b : ℂ} (c : SegCutoff a b) {u : ℂ}
    (hu : u ∉ tsupport c.χ) : segTheta c u = 0 := by
  rw [segTheta, localDbar_chi_eq_zero_of_notMem c hu, mul_zero]

namespace ChordLoop

variable (Γ : ChordLoop S)

theorem thetaK_continuousOn (k : Γ.ι) (j : S.ι) :
    ContinuousOn (Γ.thetaK k j) (S.chart j).target := by
  intro w hw
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hsrc : (S.chart j).symm w ∈ (S.chart (Γ.seg k).i).source
  · have hwT : w ∈ (transition S.chart j (Γ.seg k).i).source := ⟨hw, hsrc⟩
    have hev : Γ.thetaK k j =ᶠ[𝓝 w] fun u => conj (deriv (transition S.chart j (Γ.seg k).i) u) *
        segTheta (Γ.seg k).c (transition S.chart j (Γ.seg k).i u) := by
      filter_upwards [(transition S.chart j (Γ.seg k).i).open_source.mem_nhds hwT] with u hu
      have h2 : (S.chart j).symm u ∈ (S.chart (Γ.seg k).i).source := hu.2
      simp only [thetaK, if_pos h2]
    refine ContinuousAt.congr ?_ hev.symm
    have hd : ContinuousAt (deriv (transition S.chart j (Γ.seg k).i)) w :=
      (((analyticOnNhd_of_mem_complexGroupoid (S.holo j (Γ.seg k).i)) w hwT).deriv).continuousAt
    exact (continuous_conj.continuousAt.comp hd).mul
      ((segTheta_contDiff (Γ.seg k).c).continuous.continuousAt.comp
        (ChartSeg.transition_contDiffAt hwT).continuousAt)
  · have hK : (S.chart j).symm w ∉ (Γ.seg k).Kset := fun h => hsrc ((Γ.seg k).Kset_sub h)
    have hev : Γ.thetaK k j =ᶠ[𝓝 w] fun _ => 0 := by
      have := ((S.chart j).continuousAt_symm hw).preimage_mem_nhds
        ((Γ.seg k).isCompact_Kset.isClosed.isOpen_compl.mem_nhds hK)
      filter_upwards [this] with u hu
      by_cases h2 : (S.chart j).symm u ∈ (S.chart (Γ.seg k).i).source
      · simp only [thetaK, if_pos h2]
        rw [segTheta_eq_zero_of_notMem (Γ.seg k).c, mul_zero]
        intro ht
        apply hu
        refine ⟨_, ht, ?_⟩
        change (S.chart (Γ.seg k).i).symm (S.chart (Γ.seg k).i ((S.chart j).symm u)) = _
        exact (S.chart (Γ.seg k).i).left_inv h2
      · simp only [thetaK, if_neg h2]
    exact continuousAt_const.congr hev.symm

/-- **One chord**: `Σ_j ∫ ρ_j thetaK_k g_j = π (b − a) ∫₀¹ g(segPt)`. -/
theorem thetaK_integral [CompactSpace M] (P : ChartPartition S) (k : Γ.ι)
    (g : holForms S) :
    ∑ j ∈ @Finset.univ _ S.fintype, ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * Γ.thetaK k j w * g.1 j w =
      Real.pi * ((Γ.seg k).b - (Γ.seg k).a) *
        ∫ t in (0 : ℝ)..1, g.1 (Γ.seg k).i (segPt (Γ.seg k).a (Γ.seg k).b t) := by
  letI := S.fintype
  have hρc : ∀ l q, ContinuousOn (fun w => ((P.toPartitionOfUnity l ((S.chart q).symm w) : ℝ) : ℂ))
      (S.chart q).target := fun l q =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity l).continuous.comp_continuousOn (S.chart q).continuousOn_symm)
  -- move each chart integral to chart `i`
  have hmove : ∀ j, ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * Γ.thetaK k j w * g.1 j w =
      ∫ u in (S.chart (Γ.seg k).i).target,
        ((P.toPartitionOfUnity j ((S.chart (Γ.seg k).i).symm u) : ℝ) : ℂ) * segTheta (Γ.seg k).c u * g.1 (Γ.seg k).i u := by
    intro j
    refine setIntegral_density_change_complex j (Γ.seg k).i _ _ (fun w hw => ?_) (fun w _ hw => ?_)
      (fun u hu hu' => ?_)
    · have hp : (S.chart (Γ.seg k).i).symm (transition S.chart j (Γ.seg k).i w) = (S.chart j).symm w :=
        (S.chart (Γ.seg k).i).left_inv hw.2
      have hco : g.1 j w = (canonicalCocycle S).coeff j (Γ.seg k).i w * g.1 (Γ.seg k).i (transition S.chart j (Γ.seg k).i w) :=
        g.2.2.2 j (Γ.seg k).i w hw
      rw [canonicalCocycle_coeff_of_mem S hw] at hco
      have h2 : (S.chart j).symm w ∈ (S.chart (Γ.seg k).i).source := hw.2
      simp only [thetaK, if_pos h2, hco, hp]
      rw [Complex.normSq_eq_conj_mul_self]
      ring
    · simp only [thetaK, if_neg hw, mul_zero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hu' (P.subordinate j h)]
      simp
  rw [Finset.sum_congr rfl fun j _ => hmove j]
  -- sum the partition
  have hint : ∀ j, IntegrableOn (fun u =>
      ((P.toPartitionOfUnity j ((S.chart (Γ.seg k).i).symm u) : ℝ) : ℂ) * segTheta (Γ.seg k).c u * g.1 (Γ.seg k).i u)
      (S.chart (Γ.seg k).i).target := fun j =>
    integrableOn_target_of_vanishC (Γ.seg k).i (((hρc j (Γ.seg k).i).mul (segTheta_contDiff (Γ.seg k).c).continuous.continuousOn).mul
      (g.2.1 (Γ.seg k).i).continuousOn) (Γ.seg k).isCompact_Kset (Γ.seg k).Kset_sub fun u hu huK => by
        rw [segTheta_eq_zero_of_notMem (Γ.seg k).c (fun h => huK ⟨u, h, rfl⟩)]
        simp
  rw [← integral_finset_sum _ fun j _ => hint j]
  have hsum : ∀ u, ∑ j, ((P.toPartitionOfUnity j ((S.chart (Γ.seg k).i).symm u) : ℝ) : ℂ) * segTheta (Γ.seg k).c u *
      g.1 (Γ.seg k).i u = segTheta (Γ.seg k).c u * g.1 (Γ.seg k).i u := by
    intro u
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype,
      P.toPartitionOfUnity.sum_eq_one (mem_univ _), Complex.ofReal_one, one_mul]
  simp_rw [hsum]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
    rw [segTheta_eq_zero_of_notMem (Γ.seg k).c (fun h => hu ((Γ.seg k).hsupp h)), zero_mul]]
  exact integral_segTheta_mul (Γ.seg k).c (Γ.seg k).hc (S.chart (Γ.seg k).i).open_target (Γ.seg k).hsupp (g.2.1 (Γ.seg k).i)

/-- The holomorphic period of the chord loop. -/
def chordPeriod (g : holForms S) : ℂ :=
  ∑ k, ((Γ.seg k).b - (Γ.seg k).a) *
    ∫ t in (0 : ℝ)..1, g.1 (Γ.seg k).i (segPt (Γ.seg k).a (Γ.seg k).b t)

theorem segPt_intervalIntegrable (g : holForms S) (k : Γ.ι) :
    IntervalIntegrable (fun t => g.1 (Γ.seg k).i (segPt (Γ.seg k).a (Γ.seg k).b t))
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine (g.2.1 _).continuousOn.comp (continuous_segPt _ _).continuousOn fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  exact (Γ.seg k).hU ((Γ.seg k).c.seg_sub (segPt_mem_segment _ _ ht))

/-- The chord period as a linear functional. -/
def chordPeriodL : holForms S →ₗ[ℂ] ℂ where
  toFun := Γ.chordPeriod
  map_add' f g := by
    unfold chordPeriod
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_add, ← intervalIntegral.integral_add (Γ.segPt_intervalIntegrable f k)
      (Γ.segPt_intervalIntegrable g k)]
    rfl
  map_smul' c f := by
    unfold chordPeriod
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (fun t => (c • f).1 (Γ.seg k).i (segPt (Γ.seg k).a (Γ.seg k).b t)) =
      fun t => c * f.1 (Γ.seg k).i (segPt (Γ.seg k).a (Γ.seg k).b t) from rfl,
      intervalIntegral.integral_const_mul]
    simp only [RingHom.id_apply]
    ring

/-- **`Σ_j ∫ ρ_j θ_j g_j = π · chordPeriod`.** -/
theorem theta_integral [CompactSpace M] (P : ChartPartition S) (g : holForms S) :
    ∑ j ∈ @Finset.univ _ S.fintype, ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * dbarCoefficient (Γ.Lc j w) * g.1 j w =
      Real.pi * Γ.chordPeriod g := by
  letI := S.fintype
  have hρc : ∀ j, ContinuousOn (fun w => ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ))
      (S.chart j).target := fun j =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity j).continuous.comp_continuousOn (S.chart j).continuousOn_symm)
  have hint : ∀ j k, IntegrableOn (fun w =>
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * Γ.thetaK k j w * g.1 j w)
      (S.chart j).target := fun j k =>
    integrableOn_target_of_vanishC j (((hρc j).mul (Γ.thetaK_continuousOn k j)).mul
      (g.2.1 j).continuousOn) (isClosed_tsupport _).isCompact (P.subordinate j) fun w _ hw => by
        rw [image_eq_zero_of_notMem_tsupport hw]
        simp
  have hae : ∀ j, ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * dbarCoefficient (Γ.Lc j w) * g.1 j w =
      ∑ k, ∫ w in (S.chart j).target,
        ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * Γ.thetaK k j w * g.1 j w := by
    intro j
    rw [← integral_finset_sum _ fun k _ => hint j k]
    have hnull : ∀ᵐ w ∂(volume : Measure ℂ), w ∉ (S.chart j) '' Γ.V :=
      measure_eq_zero_iff_ae_notMem.mp ((Γ.V_finite.image _).countable.measure_zero volume)
    refine setIntegral_congr_ae (S.chart j).open_target.measurableSet ?_
    filter_upwards [hnull] with w hw hwT
    have hV : (S.chart j).symm w ∉ Γ.V := fun h => hw ⟨_, h, (S.chart j).right_inv hwT⟩
    rw [Γ.dbarCoefficient_Lc j hwT hV, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun j _ => hae j, Finset.sum_comm,
    Finset.sum_congr rfl fun k _ => Γ.thetaK_integral P k g, chordPeriod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

end ChordLoop


end ArithCoh.Theta
