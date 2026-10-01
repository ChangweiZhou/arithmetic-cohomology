module

public import RequestProject.Lattice.Summable

/-!
# T.02: the Poisson summation formula for a Euclidean lattice

We prove Poisson summation for an arbitrary full lattice `Λ` in a finite-dimensional real inner
product space, by descending the `Λ`-periodization to the torus `(ℝ/ℤ)^ι` (coordinates in a
`ℤ`-basis of `Λ`) and using Mathlib's multivariate Fourier series.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory Filter Topology ContinuousMap UnitAddTorus
open scoped FourierTransform

namespace ArithCoh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Torus

variable {ι : Type*} [Fintype ι]

/-- The quotient map `V → (ℝ/ℤ)^ι` given by the coordinates in the basis `b`. -/
def torusMap (b : Basis ι ℝ V) : C(V, UnitAddTorus ι) :=
  ⟨fun y i => ((b.repr y i : ℝ) : UnitAddCircle),
    continuous_pi fun i => continuous_quotient_mk'.comp
      ((continuous_apply i).comp b.equivFunL.continuous)⟩

lemma torusMap_apply (b : Basis ι ℝ V) (y : V) (i : ι) :
    torusMap b y i = ((b.repr y i : ℝ) : UnitAddCircle) := rfl

lemma torusMap_isQuotientMap (b : Basis ι ℝ V) : IsQuotientMap (torusMap b) := by
  have h1 : IsQuotientMap (Pi.map fun (_ : ι) (t : ℝ) => (t : UnitAddCircle)) :=
    (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  exact h1.comp b.equivFunL.toHomeomorph.isQuotientMap

lemma mFourier_torusMap (b : Basis ι ℝ V) (m : ι → ℤ) (y : V) :
    mFourier m (torusMap b y) =
      Complex.exp (2 * π * Complex.I * ∑ i, (m i : ℝ) * b.repr y i) := by
  simp only [mFourier, ContinuousMap.coe_mk, torusMap_apply, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

variable [MeasurableSpace V] [BorelSpace V]

lemma pi_basisFun_addHaar : (Pi.basisFun ℝ ι).addHaar = volume := by
  rw [Basis.addHaar_def, Basis.parallelepiped_basisFun]
  exact addHaarMeasure_eq_volume_pi ι

lemma basis_map_equivFun (b : Basis ι ℝ V) : b.map b.equivFun = Pi.basisFun ℝ ι := by
  classical
  refine Basis.eq_of_apply_eq fun i => ?_
  funext j
  simp [Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

lemma measurePreserving_equivFunL (b : Basis ι ℝ V) :
    MeasurePreserving b.equivFunL b.addHaar volume := by
  refine ⟨b.equivFunL.continuous.measurable, ?_⟩
  rw [Basis.map_addHaar]
  have : b.equivFunL.toLinearEquiv = b.equivFun := rfl
  rw [this, basis_map_equivFun, pi_basisFun_addHaar]

/-- Integrals over the torus are integrals over a fundamental domain. -/
lemma integral_torus_eq (b : Basis ι ℝ V) (G : C(UnitAddTorus ι, ℂ)) :
    ∫ z, G z ∂(Measure.pi fun _ => AddCircle.haarAddCircle) =
      ∫ v in ZSpan.fundamentalDomain b, G (torusMap b v) ∂b.addHaar := by
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  have hmp : MeasurePreserving (fun (y : ι → ℝ) (i : ι) => ((y i : ℝ) : UnitAddCircle))
      (Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 (0 + 1)))
      (Measure.pi fun _ => AddCircle.haarAddCircle) := by
    have := measurePreserving_pi (fun _ : ι => (volume : Measure ℝ).restrict (Set.Ioc 0 (0 + 1)))
      (fun _ : ι => (volume : Measure UnitAddCircle)) (fun _ => AddCircle.measurePreserving_mk 1 0)
    rwa [hvol] at this
  have hrestr : (Measure.pi fun _ => (volume : Measure ℝ).restrict (Set.Ioc 0 (0 + 1))) =
      (volume : Measure (ι → ℝ)).restrict (Set.univ.pi fun _ => Set.Ico 0 1) := by
    rw [← Measure.restrict_pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun _ => Set.Ioc 0 (0 + 1)),
      ← volume_pi]
    apply Measure.restrict_congr_set
    rw [zero_add]
    exact Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable G.continuous.aestronglyMeasurable,
    hrestr]
  have hFD : ZSpan.fundamentalDomain b =
      b.equivFunL ⁻¹' (Set.univ.pi fun _ => Set.Ico 0 1) := by
    ext v; simp [ZSpan.mem_fundamentalDomain]
  rw [hFD]
  exact ((measurePreserving_equivFunL b).setIntegral_preimage_emb
    b.equivFunL.toHomeomorph.measurableEmbedding
    (fun y => G fun i => ((y i : ℝ) : UnitAddCircle)) _).symm

end Torus

section Lattice

variable [MeasurableSpace V] [BorelSpace V]
variable (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma isAddFundamentalDomain_latticeBasis (μ : Measure V) :
    IsAddFundamentalDomain Λ (ZSpan.fundamentalDomain (latticeBasis Λ)) μ :=
  ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ Λ) μ

lemma covolume_pos' : 0 < ZLattice.covolume Λ := ZLattice.covolume_pos Λ volume

lemma addHaar_latticeBasis_eq :
    (latticeBasis Λ).addHaar = (ENNReal.ofReal (ZLattice.covolume Λ))⁻¹ • volume := by
  haveI : Measure.IsAddHaarMeasure ((ENNReal.ofReal (ZLattice.covolume Λ))⁻¹ • volume : Measure V) :=
    Measure.IsAddHaarMeasure.smul volume (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (covolume_pos' Λ)).ne')
  rw [Basis.addHaar_eq_iff]
  have hfin : volume (ZSpan.fundamentalDomain (latticeBasis Λ)) ≠ ⊤ :=
    (ZSpan.fundamentalDomain_isBounded (latticeBasis Λ)).measure_lt_top.ne
  have h1 : volume (parallelepiped (latticeBasis Λ)) = ENNReal.ofReal (ZLattice.covolume Λ) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain Λ volume
      (isAddFundamentalDomain_latticeBasis Λ volume), Measure.real, ENNReal.ofReal_toReal hfin]
    exact (measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)).symm
  rw [Basis.coe_parallelepiped, Measure.smul_apply, h1, smul_eq_mul,
    ENNReal.inv_mul_cancel (by simpa using covolume_pos' Λ) ENNReal.ofReal_ne_top]

lemma integral_addHaar_latticeBasis (h : V → ℂ) :
    ∫ v, h v ∂(latticeBasis Λ).addHaar = (ZLattice.covolume Λ : ℂ)⁻¹ * ∫ v, h v := by
  rw [addHaar_latticeBasis_eq, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (covolume_pos' Λ).le, Complex.real_smul]
  push_cast; ring

lemma setIntegral_norm_le_restrict {μ : Measure V} {s : Set V} (hs : μ s < ⊤)
    (K : TopologicalSpace.Compacts V) (hK : s ⊆ K) (φ : C(V, ℂ)) :
    ∫ v in s, ‖φ v‖ ∂μ ≤ ‖φ.restrict K‖ * μ.real s := by
  have := norm_setIntegral_le_of_norm_le_const (f := fun v => ‖φ v‖) (C := ‖φ.restrict K‖) hs
    (fun x hx => by
      rw [norm_norm]
      exact (φ.restrict K).norm_coe_le_norm ⟨x, hK hx⟩)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ this)

/-- Unfolding the integral of a periodization over a fundamental domain. -/
lemma integral_fd_periodize (f : C(V, ℂ))
    (hf : ∀ K : TopologicalSpace.Compacts V,
      Summable fun g : Λ => ‖(f.comp (ContinuousMap.addRight (g : V))).restrict K‖)
    (hint : Integrable f (latticeBasis Λ).addHaar) (w : V) (hw : w ∈ dualLattice Λ) :
    ∫ v in ZSpan.fundamentalDomain (latticeBasis Λ),
        Complex.exp (-(2 * π * Complex.I * inner ℝ w v)) * ∑' g : Λ, f (v + g)
          ∂(latticeBasis Λ).addHaar =
      ∫ v, Complex.exp (-(2 * π * Complex.I * inner ℝ w v)) * f v ∂(latticeBasis Λ).addHaar := by
  set μ := (latticeBasis Λ).addHaar
  set F := ZSpan.fundamentalDomain (latticeBasis Λ)
  set e : V → ℂ := fun v => Complex.exp (-(2 * π * Complex.I * inner ℝ w v)) with he_def
  have hecont : Continuous e := by fun_prop
  have he : ∀ v (g : Λ), e (v + g) = e v := by
    intro v g
    obtain ⟨n, hn⟩ := hw g g.2
    simp only [he_def, inner_add_right]
    rw [real_inner_comm (g : V) w, hn, show -(2 * π * Complex.I * ((inner ℝ w v + n : ℝ) : ℂ)) =
      -(2 * π * Complex.I * (inner ℝ w v : ℂ)) + (-n : ℤ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hne : ∀ v, ‖e v‖ = 1 := by
    intro v
    rw [he_def, Complex.norm_exp]
    simp
  have hFbdd : Bornology.IsBounded F := ZSpan.fundamentalDomain_isBounded _
  have hFfin : μ F < ⊤ := hFbdd.measure_lt_top
  let K : TopologicalSpace.Compacts V := ⟨closure F, hFbdd.isCompact_closure⟩
  have hFK : F ⊆ K := subset_closure
  have hintF : ∀ φ : C(V, ℂ), IntegrableOn φ F μ := fun φ =>
    (φ.continuous.continuousOn.integrableOn_compact K.isCompact).mono_set hFK
  have hint' : Integrable (fun v => e v * f v) μ := by
    refine hint.bdd_mul (c := 1) (hecont.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun v => (hne v).le
  haveI : VAddInvariantMeasure Λ V μ :=
    ⟨fun c s _ => by simpa [Submodule.vadd_def] using measure_preimage_add μ (c : V) s⟩
  rw [(isAddFundamentalDomain_latticeBasis Λ μ).integral_eq_tsum' _ hint']
  have h1 : ∀ g : Λ, ∫ x in F, e (-g +ᵥ x) * f (-g +ᵥ x) ∂μ =
      ∫ x in F, e x * f (x + ((-g : Λ) : V)) ∂μ := by
    intro g
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _) fun x _ => ?_
    simp only [Submodule.vadd_def, vadd_eq_add]
    rw [add_comm, he]
  rw [tsum_congr h1]
  rw [show (∑' g : Λ, ∫ x in F, e x * f (x + ((-g : Λ) : V)) ∂μ) =
      ∑' g : Λ, ∫ x in F, e x * f (x + (g : V)) ∂μ from
    (Equiv.neg Λ).tsum_eq (fun g => ∫ x in F, e x * f (x + (g : V)) ∂μ)]
  simp_rw [← tsum_mul_left]
  refine (integral_tsum_of_summable_integral_norm (fun g => ?_) ?_).symm
  · exact (hintF (ContinuousMap.mk e hecont * f.comp (ContinuousMap.addRight (g : V))))
  · refine Summable.of_nonneg_of_le (fun g => integral_nonneg fun _ => norm_nonneg _)
      (fun g => ?_) ((hf K).mul_right (μ.real F))
    have := setIntegral_norm_le_restrict hFfin K hFK (f.comp (ContinuousMap.addRight (g : V)))
    refine le_trans (le_of_eq ?_) this
    refine setIntegral_congr_fun (ZSpan.fundamentalDomain_measurableSet _) fun x _ => ?_
    have h2 := hne x
    simp only [he_def] at h2
    simp [h2]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma exp_two_pi_int (n : ℤ) (z : ℂ) :
    Complex.exp (z + 2 * π * Complex.I * n) = Complex.exp z := by
  rw [Complex.exp_add, show 2 * π * Complex.I * n = n * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma fourier_eq_integral_exp (f : V → ℂ) (w : V) :
    𝓕 f w = ∫ v, Complex.exp (-(2 * π * Complex.I * inner ℝ w v)) * f v := by
  rw [Real.fourier_eq]
  congr 1; ext v
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_comm]
  congr 2; push_cast; ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The bijection `ℤ^ι ≃ Λ^#` given by the inner-product dual basis. -/
def dualEquiv : (Free.ChooseBasisIndex ℤ Λ → ℤ) ≃ dualLattice Λ :=
  ((Basis.span ((innerDualBasis (latticeBasis Λ)).linearIndependent.restrict_scalars'
    ℤ)).equivFun.symm.trans (LinearEquiv.ofEq _ _ (dualLattice_eq_span Λ).symm)).toEquiv

omit [MeasurableSpace V] [BorelSpace V] in
lemma dualEquiv_apply (m : Free.ChooseBasisIndex ℤ Λ → ℤ) :
    (dualEquiv Λ m : V) = ∑ i, (m i : ℝ) • innerDualBasis (latticeBasis Λ) i := by
  simp [dualEquiv, Basis.equivFun_symm_apply, Basis.span_apply, Int.cast_smul_eq_zsmul]

omit [MeasurableSpace V] [BorelSpace V] in
lemma inner_dualEquiv (m : Free.ChooseBasisIndex ℤ Λ → ℤ) (v : V) :
    inner ℝ (dualEquiv Λ m : V) v = ∑ i, (m i : ℝ) * (latticeBasis Λ).repr v i := by
  rw [dualEquiv_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, innerDualBasis_apply, inner_innerDualVec_left]

omit [MeasurableSpace V] [BorelSpace V] in
lemma sub_mem_of_torusMap_eq {a a' : V} (h : torusMap (latticeBasis Λ) a = torusMap (latticeBasis Λ) a') :
    a' - a ∈ Λ := by
  classical
  set b := latticeBasis Λ
  have hi : ∀ i, ∃ n : ℤ, b.repr (a' - a) i = n := by
    intro i
    have hq := congrFun h i
    simp only [torusMap_apply] at hq
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hq)
    refine ⟨n, ?_⟩
    simp only [map_sub, Finsupp.coe_sub, Pi.sub_apply]
    rw [sub_eq_neg_add, ← hn]; simp
  choose n hn using hi
  have : a' - a = ∑ i, n i • b i := by
    rw [← b.sum_repr (a' - a)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hn, Int.cast_smul_eq_zsmul]
  rw [this]
  exact (span_latticeBasis Λ).le
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (subset_span ⟨i, rfl⟩))

/-- **T.02 (general form).** Poisson summation over a full Euclidean lattice `Λ ⊂ V`:
`∑_{g ∈ Λ} f(x + g) = covol(Λ)⁻¹ ∑_{w ∈ Λ^#} 𝓕f(w) e^{2πi⟪w, x⟫}`. -/
theorem tsum_eq_tsum_fourier (f : C(V, ℂ))
    (hf : ∀ K : TopologicalSpace.Compacts V,
      Summable fun g : Λ => ‖(f.comp (ContinuousMap.addRight (g : V))).restrict K‖)
    (hint : Integrable f) (hsum : Summable fun w : dualLattice Λ => 𝓕 (f : V → ℂ) w) (x : V) :
    ∑' g : Λ, f (x + g) = (ZLattice.covolume Λ : ℂ)⁻¹ *
      ∑' w : dualLattice Λ, 𝓕 (f : V → ℂ) w * Complex.exp (2 * π * Complex.I * inner ℝ (w : V) x) := by
  classical
  set b := latticeBasis Λ
  have hP := ContinuousMap.summable_of_locally_summable_norm hf
  set P : C(V, ℂ) := ∑' g : Λ, f.comp (ContinuousMap.addRight (g : V)) with hPdef
  have hPapply : ∀ v, P v = ∑' g : Λ, f (v + g) := fun v => by
    rw [hPdef, ← ContinuousMap.tsum_apply hP]; rfl
  have hper : Function.FactorsThrough P (torusMap b) := by
    intro a a' h
    have hmem := sub_mem_of_torusMap_eq Λ h
    rw [hPapply, hPapply]
    have ha : a' = a + ((⟨a' - a, hmem⟩ : Λ) : V) := by simp
    rw [ha]
    refine (Equiv.tsum_eq (Equiv.addLeft (⟨a' - a, hmem⟩ : Λ)) (fun g : Λ => f (a + g))).symm.trans ?_
    congr 1; ext g
    simp only [Equiv.coe_addLeft, Submodule.coe_add]
    congr 1; abel
  set Pb := (torusMap_isQuotientMap b).lift P hper
  have hPb : ∀ v, Pb (torusMap b v) = P v := fun v =>
    DFunLike.congr_fun ((torusMap_isQuotientMap b).lift_comp P hper) v
  have hint_b : Integrable f b.addHaar := by
    rw [addHaar_latticeBasis_eq]
    exact hint.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (covolume_pos' Λ)).ne')
  have hcoef : ∀ m, mFourierCoeff Pb m =
      (ZLattice.covolume Λ : ℂ)⁻¹ * 𝓕 (f : V → ℂ) (dualEquiv Λ m) := by
    intro m
    have h1 : mFourierCoeff Pb m =
        ∫ z, (mFourier (-m) * Pb) z ∂(Measure.pi fun _ => AddCircle.haarAddCircle) := rfl
    rw [h1, integral_torus_eq b]
    have h2 : ∀ v, (mFourier (-m) * Pb) (torusMap b v) =
        Complex.exp (-(2 * π * Complex.I * inner ℝ (dualEquiv Λ m : V) v)) *
          ∑' g : Λ, f (v + g) := by
      intro v
      rw [ContinuousMap.mul_apply, hPb, hPapply, mFourier_torusMap, inner_dualEquiv]
      congr 2
      simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
      push_cast; ring
    simp_rw [h2]
    rw [integral_fd_periodize Λ f hf hint_b _ (dualEquiv Λ m).2, integral_addHaar_latticeBasis,
      fourier_eq_integral_exp]
  have hs : Summable (mFourierCoeff Pb) := by
    have : mFourierCoeff Pb = fun m => (ZLattice.covolume Λ : ℂ)⁻¹ *
        ((fun w : dualLattice Λ => 𝓕 (f : V → ℂ) w) ∘ dualEquiv Λ) m := funext hcoef
    rw [this]
    exact ((dualEquiv Λ).summable_iff.mpr hsum).mul_left _
  have key := (hasSum_mFourier_series_apply_of_summable hs (torusMap b x)).tsum_eq
  rw [hPb, hPapply] at key
  rw [← key, ← (dualEquiv Λ).tsum_eq, ← tsum_mul_left]
  congr 1; ext m
  rw [hcoef, mFourier_torusMap, inner_dualEquiv, smul_eq_mul]
  push_cast; ring

end Lattice

end ArithCoh
