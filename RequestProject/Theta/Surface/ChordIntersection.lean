module

public import RequestProject.Theta.Surface.ChordPairing

/-!
# L2′: the intersection form is integral (modulo the chord realisation of loops)

Re-proof of jacobian-variety's `Bf_mem` (`Surface/PeriodDiscrete.lean`, MIT licence,
https://github.com/tangentproofs/jacobian-variety) in real-form language: for a closed chord loop `Γ`,
`J = Im(dFs/Fs)` is a closed form with periods in `2πℤ`, `R = Re(dFs/Fs)` is exact (zero periods), and
`∫ J ∧ Re(g dz) = 2π Re(chordPeriod Γ g)`. By the Hodge input `J ≡ Re(f dz)` with `f = 2πi · rieszForm(chordPeriod Γ)`,
so `Im δ(rieszForm (chordPeriod Γ)) ∈ ℤ` for every chart loop `δ`.

* **`im_chainIntegral_rieszForm_mem`**: the integrality statement for one chord loop;
* `ChordRealizable S`: every chart loop has the holomorphic periods of a closed chord loop (step 1);
* **`loopIntersectionIntegral_of_chordRealizable`**: `Hodge → ChordRealizable → L2′`.
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Archimedean

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

theorem formInner_conj_symm [CompactSpace M] (P : ChartPartition S) (f g : holForms S) :
    formInner S P g f = conj (formInner S P f g) := by
  letI := S.fintype
  unfold formInner
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_ofReal, conj_conj]
  ring

/-- `Im ⟨h, ·⟩ = 0` forces `h = 0`. -/
theorem eq_zero_of_im_formInner [CompactSpace M] [T2Space M] (P : ChartPartition S) {h : holForms S}
    (hh : ∀ g, (formInner S P h g).im = 0) : h = 0 := by
  refine eq_zero_of_formInner_self_eq_zero S P ?_
  have h1 := hh (I • h)
  rw [formInner_smul_right, conj_I] at h1
  have hre : (formInner S P h h).re = 0 := by
    simpa [Complex.mul_im] using h1
  have him : (formInner S P h h).im = 0 := hh h
  exact Complex.ext hre him

namespace ChordLoop

variable [T2Space M] (Γ : ChordLoop S)

theorem Rform_chainPeriod_eq_re (δ : ChartLoop S) :
    Γ.Rform.chainPeriod δ.chain = (Γ.Lperiod δ.chain).re := by
  rw [SmoothRealForm.chainPeriod, Lperiod, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hint : IntervalIntegrable (fun t => Γ.Lc (δ.chain.index k) (δ.chain.curve k t)
      (deriv (δ.chain.curve k) t)) MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable ((((Γ.Lc_smooth _).continuousOn).comp
      (δ.chain.smooth k).continuous.continuousOn (δ.chain.mem k)).clm_apply
      ((δ.chain.smooth k).continuous_deriv le_rfl).continuousOn)
  rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm hint]
  rfl

theorem Rform_chainPeriod_eq_zero (δ : ChartLoop S) : Γ.Rform.chainPeriod δ.chain = 0 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (Γ.exp_Lperiod_loop δ)
  rw [Rform_chainPeriod_eq_re, hn]
  simp [Complex.mul_re]

variable [CompactSpace M]

/-- The pointwise identity, integrated. -/
theorem formWedge_J_add_R (P : ChartPartition S) (g : holForms S) :
    formWedge S P Γ.Jform (realPartForm g).toSmooth +
      formWedge S P Γ.Rform (realPartForm (-I • g)).toSmooth =
      2 * Real.pi * (Γ.chordPeriod g).re := by
  letI := S.fintype
  have hρc : ∀ j, ContinuousOn (fun w => ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ))
      (S.chart j).target := fun j =>
    continuous_ofReal.comp_continuousOn
      ((P.toPartitionOfUnity j).continuous.comp_continuousOn (S.chart j).continuousOn_symm)
  have hθc : ∀ j, ContinuousOn (fun w => dbarCoefficient (Γ.Lc j w)) (S.chart j).target := fun j =>
    (dbarCoefficient.restrictScalars ℝ).continuous.comp_continuousOn (Γ.Lc_smooth j).continuousOn
  have hint : ∀ j, IntegrableOn (fun w => ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) *
      dbarCoefficient (Γ.Lc j w) * g.1 j w) (S.chart j).target := fun j =>
    integrableOn_target_of_vanishC j (((hρc j).mul (hθc j)).mul (g.2.1 j).continuousOn)
      (isClosed_tsupport _).isCompact (P.subordinate j) fun w _ hw => by
        rw [image_eq_zero_of_notMem_tsupport hw]
        simp
  have h := congrArg (fun z : ℂ => 2 * z.re) (Γ.theta_integral P g)
  simp only [Complex.re_sum] at h
  have hre : ∀ j, (∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ) * dbarCoefficient (Γ.Lc j w) *
        g.1 j w).re = ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ).re *
        (dbarCoefficient (Γ.Lc j w) * g.1 j w).re := by
    intro j
    have := integral_re (hint j)
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [Complex.mul_re, mul_assoc]
  simp only [hre] at h
  unfold formWedge
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ j, (∫ z in (S.chart j).target, P.toPartitionOfUnity j ((S.chart j).symm z) *
      cw (Γ.Jform.coeff j z) ((realPartForm g).toSmooth.coeff j z)) +
      (∫ z in (S.chart j).target, P.toPartitionOfUnity j ((S.chart j).symm z) *
      cw (Γ.Rform.coeff j z) ((realPartForm (-I • g)).toSmooth.coeff j z)) =
      2 * ∫ w in (S.chart j).target,
      ((P.toPartitionOfUnity j ((S.chart j).symm w) : ℝ) : ℂ).re *
        (dbarCoefficient (Γ.Lc j w) * g.1 j w).re := by
    intro j
    rw [← integral_add (integrableOn_wedge_density P _ _ j) (integrableOn_wedge_density P _ _ j),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change P.toPartitionOfUnity j ((S.chart j).symm z) *
        cw (imCov (Γ.Lc j z)) (reMulCLM (g.1 j z)) +
      P.toPartitionOfUnity j ((S.chart j).symm z) *
        cw (reCov (Γ.Lc j z)) (reMulCLM (-I * g.1 j z)) = _
    rw [← mul_add, cw_im_re_add]
    simp only [Complex.ofReal_re]
    ring
  rw [Finset.sum_congr rfl fun j _ => hpt j, ← Finset.mul_sum]
  rw [h]
  simp [Complex.mul_re]
  ring

/-- **The pairing**: `∫ J ∧ Re(g dz) = 2π Re(chordPeriod Γ g)` (Hodge input for the exactness of `R`). -/
theorem formWedge_Jform [PreconnectedSpace M] [Nonempty M] (hH : HodgeDecompositionExistsSmooth S)
    (P : SmoothChartPartition S) (g : holForms S) :
    formWedge S P.toChartPartition Γ.Jform (realPartForm g).toSmooth =
      2 * Real.pi * (Γ.chordPeriod g).re := by
  obtain ⟨φ, hφ, hex⟩ := exact_of_zero_periods hH Γ.Rform Γ.Rform_isClosedForm
    Γ.Rform_chainPeriod_eq_zero
  have hR : formWedge S P.toChartPartition Γ.Rform (realPartForm (-I • g)).toSmooth = 0 := by
    rw [formWedge_congr_left _ _ hex]
    exact formWedge_dForm_eq_zero P hφ _
      (RealForm.isClosedForm_toSmooth (realPartForm_isClosedForm _))
  have := Γ.formWedge_J_add_R P.toChartPartition g
  rw [hR, add_zero] at this
  exact this

/-- **Integrality for one chord loop**: `Im δ (rieszForm (chordPeriod Γ)) ∈ ℤ`. -/
theorem im_chainIntegral_rieszForm_mem [PreconnectedSpace M] [Nonempty M]
    (hH : HodgeDecompositionExistsSmooth S) (δ : ChartLoop S) :
    ∃ n : ℤ, (chainIntegral S δ (rieszForm Γ.chordPeriodL)).im = n := by
  obtain ⟨P⟩ := exists_smoothChartPartition S
  -- Hodge: `J = Re(f dz) + dφ`
  obtain ⟨f, φ, hφd⟩ := hH Γ.Jform Γ.Jform_isClosedForm
  have hφs : ChartSmooth S φ := fun i => by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen (S.chart i).open_target]
    refine ⟨fun z hz => (hφd i z hz).differentiableAt.differentiableWithinAt, ?_⟩
    refine (((Γ.Jform.smooth i).sub (reMulCLM.contDiff.comp_contDiffOn
      (((f.2.1 i).analyticOnNhd (S.chart i).open_target).restrictScalars (𝕜 := ℝ)
        |>.contDiffOn_of_completeSpace)))).congr fun z hz => (hφd i z hz).fderiv
  have hJ : ∀ i, ∀ z ∈ (S.chart i).target, Γ.Jform.coeff i z =
      (realPartForm f).toSmooth.coeff i z + fderiv ℝ (φ ∘ (S.chart i).symm) z := fun i z hz => by
    rw [(hφd i z hz).fderiv]
    change _ = reMulCLM (f.1 i z) + _
    abel
  -- `Im ⟨f, g⟩ = 2π Re(chordPeriod g)`
  have hf : ∀ g, (formInner S P.toChartPartition f g).im = 2 * Real.pi * (Γ.chordPeriod g).re := by
    intro g
    rw [← formWedge_realPartForm, ← Γ.formWedge_Jform hH P g]
    exact (formWedge_add_exact P _ _ _ (RealForm.isClosedForm_toSmooth
      (realPartForm_isClosedForm g)) hφs hJ).symm
  -- hence `f = 2πi · ν`
  set ν := rieszForm Γ.chordPeriodL
  have hfν : f = ((2 * Real.pi : ℝ) * I : ℂ) • ν := by
    rw [← sub_eq_zero]
    refine eq_zero_of_im_formInner P.toChartPartition fun g => ?_
    have hadd : formInner S P.toChartPartition (f - ((2 * Real.pi : ℝ) * I : ℂ) • ν) g =
        formInner S P.toChartPartition f g - ((2 * Real.pi : ℝ) * I) *
          formInner S P.toChartPartition ν g := by
      rw [sub_eq_add_neg, formInner_add_left,
        show -(((2 * Real.pi : ℝ) * I : ℂ) • ν) = (-((2 * Real.pi : ℝ) * I : ℂ)) • ν from
          (neg_smul _ _).symm, formInner_smul_left]
      ring
    rw [hadd, Complex.sub_im, hf, formInner_conj_symm, formInner_rieszForm]
    change _ - (((2 * Real.pi : ℝ) * I) * conj (Γ.chordPeriod g)).im = 0
    simp [Complex.mul_im]
  -- periods of `J` along `δ` are `Re δ(f) ∈ 2πℤ`
  have hper : Γ.Jform.chainPeriod δ.chain = (chainIntegral S δ f).re :=
    sub_eq_zero.1 (sum_period_sub_re_chainIntegral_eq_zero Γ.Jform.coeff
      (fun i => (Γ.Jform.smooth i).continuousOn) f φ hφd δ)
  obtain ⟨n, hn⟩ := Γ.Jform_chainPeriod_mem δ
  refine ⟨-n, ?_⟩
  rw [hper, hfν, map_smul, smul_eq_mul] at hn
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
    Complex.I_im, zero_sub, mul_one, Complex.mul_im] at hn
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  push_cast
  nlinarith [hn, Real.pi_pos]

end ChordLoop

/-! ### L2′ modulo step 1 -/

variable (S) in
/-- **Step 1**: every chart loop has the holomorphic periods of a closed chord loop. -/
def ChordRealizable [T2Space M] : Prop :=
  ∀ γ : ChartLoop S, ∃ Γ : ChordLoop S, Γ.chordPeriodL = chainIntegral S γ

/-- **L2′ from the Hodge input and step 1.** -/
theorem loopIntersectionIntegral_of_chordRealizable [CompactSpace M] [T2Space M]
    [PreconnectedSpace M] [Nonempty M] (hH : HodgeDecompositionExistsSmooth S)
    (hC : ChordRealizable S) : LoopIntersectionIntegral S := by
  intro b
  have hint : ∀ t s, ∃ n : ℤ, intersectionMatrix b t s = n := by
    intro t s
    obtain ⟨γ, hγ⟩ := (mem_loopPeriods_iff (S := S)).1 (b t).2
    obtain ⟨δ, hδ⟩ := (mem_loopPeriods_iff (S := S)).1 (b s).2
    obtain ⟨Γ, hΓ⟩ := hC γ
    obtain ⟨n, hn⟩ := Γ.im_chainIntegral_rieszForm_mem hH δ
    refine ⟨n, ?_⟩
    rw [intersectionMatrix, ← hδ, ← hγ, ← hΓ]
    exact hn
  choose E hE using hint
  exact ⟨Matrix.of E, by ext t s; simp [hE]⟩

end ArithCoh.Theta
