module

public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrumModes

/-!
# The flat-torus spectrum identifications (`TorusScalarSpectrumIdentification`,
`TorusSpinSpectrumIdentification`)

For a line atlas on the flat torus `ℂ/(ℤ + τℤ)` with the charts `torusChart a b hb`, cocycle the
lattice character `charExp ε δ`, unit area density and unit Hermitian metric (the trivial line and
the flat spin lines `torusSpin a b hb ε δ`, with the flat metric `|dz|²`):

* `mkSection`: smooth twisted periodic functions are smooth sections; `mode k` is the section of
  the twisted plane wave `wave ε δ k` (descending to the Fourier monomial `mFourier k`).
* `inner_mode_mode`: `⟪mode k, mode l⟫ = b δ_{kl}`; `normalizedMode k = b^{-1/2} • mode k` is
  orthonormal in AtlasPort's `L²` space.
* `parseval_normalizedMode`: for every smooth section `s`, `∑ |⟪êₖ, s⟫|² = ‖s‖²` (Fourier
  Parseval on `(ℝ/ℤ)²` transported through `inner_emb`); hence the modes form a Hilbert basis
  `torusModeBasis` (the unitary to `L²((ℝ/ℤ)²)`, sending `êₖ` to `mFourierLp k`, is `torusUnitary`).
* `resolvent_mode`: `(1 + ∂̄*∂̄)⁻¹ êₖ = (1 + |cₖ|²)⁻¹ êₖ` with `4|cₖ|² = spinHalfIndexEigenvalue`.
* `torus_positiveSpectrumMatch`, and the two named Props of `PaperJTorus.lean`:
  `torusScalarSpectrumIdentification`, `torusSpinSpectrumIdentification` (every `ε δ`), and the
  unconditional normalization test `flatTorusPaperJ_eq_uncond`.
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory Complex
open scoped ContDiff Manifold Real InnerProductSpace ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.ForwardFlatTorus
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum

local instance torusSpecCircleMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance torusSpecCircleProbability :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable (a b : ℝ) (hb : 0 < b) (ε δ : Bool)
  (𝔛 : LineAtlas FlatTorus) (idx : 𝔛.ι → Bool × Bool)
  (hchart : ∀ i, 𝔛.chart i = torusChart a b hb (idx i))
  (hcoeff : ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
    𝔛.coeff i j z = charExp ε δ (lift (idx i) ((𝔛.chart i).symm z) - lift (idx j) ((𝔛.chart i).symm z)))

/-! ### Sections from twisted periodic functions -/

/-- A smooth twisted periodic function is a smooth section (coefficients `V ∘ C⁻¹`). -/
def mkSection (V : ℝ × ℝ → ℂ) (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun _ z => V ((coordHomeo a b hb).symm z.val), by
    refine ⟨fun i => ⟨fun z => V ((coordHomeo a b hb).symm z),
      (hd.comp (contDiff_coordHomeo_symm a b hb)).contDiffOn, fun z => rfl⟩, ?_⟩
    intro i j z hz
    have hz1 : z ∈ (𝔛.chart i).target := hz.1.1
    have hz2 : (𝔛.chart i).symm z ∈ (𝔛.chart j).source := hz.2.1
    change V ((coordHomeo a b hb).symm z) = 𝔛.coeff i j z *
      V ((coordHomeo a b hb).symm (𝔛.chart j ((𝔛.chart i).symm z)))
    set p := (𝔛.chart i).symm z with hpdef
    have hpi : p ∈ (torusChart a b hb (idx i)).source := by
      rw [← hchart]; exact (𝔛.chart i).map_target hz1
    have hpj : p ∈ (torusChart a b hb (idx j)).source := by rw [← hchart]; exact hz2
    have hli : (coordHomeo a b hb).symm z = lift (idx i) p := by
      have hzt : z ∈ (torusChart a b hb (idx i)).target := by rw [← hchart]; exact hz1
      have hq := (mem_torusChart_target a b hb).mp hzt
      have hp' : p = mk ((coordHomeo a b hb).symm z) := by rw [hpdef, hchart, torusChart_symm_eq]
      rw [hp', lift_mk_of_mem_box hq]
    have hlj : (coordHomeo a b hb).symm (𝔛.chart j p) = lift (idx j) p := by
      rw [hchart, torusChart_eq, Homeomorph.symm_apply_apply]
    obtain ⟨m, n, hmn⟩ := lift_sub_int a b hb hpi hpj
    have hj : lift (idx j) p = lift (idx i) p + ((m : ℝ), (n : ℝ)) := by rw [← hmn]; abel
    rw [hli, hlj, hcoeff i j z ⟨hz1, hz2⟩, ← hpdef, hj, hV, ← mul_assoc,
      show lift (idx i) p - (lift (idx i) p + ((m : ℝ), (n : ℝ))) = -((m : ℝ), (n : ℝ)) by abel,
      charExp_neg_mul, one_mul]⟩

theorem coef_mkSection (V : ℝ × ℝ → ℂ) (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V) {j : 𝔛.ι}
    {z : ℂ} (hz : z ∈ (𝔛.chart j).target) :
    complexFibreOriginalLineCoefficient 𝔛 (mkSection a b hb ε δ 𝔛 idx hchart hcoeff V hV hd) j z =
      V ((coordHomeo a b hb).symm z) := by
  classical
  unfold complexFibreOriginalLineCoefficient
  rw [dif_pos (show z ∈ (complexFibreLineFrameChart 𝔛 j).target from hz)]
  rfl

theorem charExp_ne_zero (q : ℝ × ℝ) : charExp ε δ q ≠ 0 := Complex.exp_ne_zero _

theorem secV_mkSection (V : ℝ × ℝ → ℂ) (hV : TwPer ε δ V) (hd : ContDiff ℝ ∞ V) :
    secV ε δ 𝔛 idx (mkSection a b hb ε δ 𝔛 idx hchart hcoeff V hV hd) = V := by
  funext q
  obtain ⟨j, hj⟩ := 𝔛.cover (mk q)
  have hj' : mk q ∈ (torusChart a b hb (idx j)).source := by rw [← hchart]; exact hj
  obtain ⟨m, n, hmn⟩ := lift_mk_eq_add (idx j) q
  have hbox := lift_mem_box a b hb hj'
  rw [hmn] at hbox
  have hz : coordHomeo a b hb (q + ((m : ℝ), (n : ℝ))) ∈ (𝔛.chart j).target := by
    rw [hchart, mem_torusChart_target, Homeomorph.symm_apply_apply]; exact hbox
  have h1 := coef_eq_secV a b hb ε δ 𝔛 idx hchart hcoeff
    (mkSection a b hb ε δ 𝔛 idx hchart hcoeff V hV hd) hz
  rw [coef_mkSection a b hb ε δ 𝔛 idx hchart hcoeff V hV hd hz, Homeomorph.symm_apply_apply,
    hV, secV_twPer] at h1
  exact (mul_left_cancel₀ (charExp_ne_zero ε δ _) h1).symm

/-! ### The modes -/

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (hA : ∀ i z, A.weight i z = 1) (hH : ∀ i z, H.weight i z = 1)

/-- The smooth section of the twisted plane wave `k`. -/
def mode (k : Fin 2 → ℤ) : ComplexFibreLineEnergySection 𝔛 P A H :=
  (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
    (mkSection a b hb ε δ 𝔛 idx hchart hcoeff (wave ε δ k) (wave_twPer ε δ k) (wave_contDiff ε δ k))

theorem secV_mode (k : Fin 2 → ℤ) :
    secV ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H
      (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k)) = wave ε δ k := by
  rw [mode, LinearEquiv.apply_symm_apply, secV_mkSection]

theorem secU_mode (k : Fin 2 → ℤ) (x : UnitAddTorus (Fin 2)) :
    secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H
      (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k)) (tt x) = UnitAddTorus.mFourier k x := by
  rw [← desc_secV, secV_mode, desc_wave]

/-- The torus function of a smooth section, in the Fourier variables. -/
def torusFn (s : ComplexFibreLineEnergySection 𝔛 P A H) (x : UnitAddTorus (Fin 2)) : ℂ :=
  secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H s) (tt x)

include hchart hcoeff in
theorem torusFn_continuous (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    Continuous (torusFn ε δ 𝔛 idx P A H s) :=
  (secU_continuous a b hb ε δ 𝔛 idx hchart hcoeff _).comp continuous_tt

include hA hH in
theorem inner_mode_left (k : Fin 2 → ℤ) (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k),
        complexFibreLineL2Embedding 𝔛 P A H s⟫_ℂ =
      b * UnitAddTorus.mFourierCoeff (torusFn ε δ 𝔛 idx P A H s) k := by
  rw [inner_emb a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH]
  congr 1
  unfold UnitAddTorus.mFourierCoeff torusFn
  apply integral_congr_ae
  filter_upwards with x
  rw [secU_mode, UnitAddTorus.mFourier_neg, smul_eq_mul, Complex.star_def]

include hA hH in
theorem inner_dbar_mode_left (k : Fin 2 → ℤ) (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2SmoothDbar 𝔛 P H A (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k),
        complexFibreLineL2SmoothDbar 𝔛 P H A s⟫_ℂ =
      ((Complex.normSq (cst a b ε δ k) : ℝ) : ℂ) *
        ⟪complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k),
          complexFibreLineL2Embedding 𝔛 P A H s⟫_ℂ := by
  rw [inner_mode_left a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH,
    inner_smoothDbar a b hb ε δ 𝔛 idx hchart hcoeff P A H hH, secV_mode]
  set S := complexFibreLineEnergySectionEquiv 𝔛 P A H s
  have hSd := secV_contDiff a b hb ε δ 𝔛 idx hchart hcoeff S
  have hdesc : ∀ x, desc ε δ (dbarOf a b hb (wave ε δ k)) (tt x) =
      cst a b ε δ k * UnitAddTorus.mFourier k x := by
    intro x
    rw [← desc_wave ε δ k x]
    simp only [desc, dbarOf_wave]
    ring
  have hIBP := coeff_desc_dbarOf a b hb ε δ (secV_twPer ε δ 𝔛 idx S) hSd k
  rw [desc_secV] at hIBP
  have hint : ∫ x : UnitAddTorus (Fin 2), star (desc ε δ (dbarOf a b hb (wave ε δ k)) (tt x)) *
        desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx S)) (tt x) =
      conj (cst a b ε δ k) *
        UnitAddTorus.mFourierCoeff (fun x => desc ε δ (dbarOf a b hb (secV ε δ 𝔛 idx S)) (tt x)) k := by
    unfold UnitAddTorus.mFourierCoeff
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [hdesc, UnitAddTorus.mFourier_neg, smul_eq_mul, star_mul']
    simp only [Complex.star_def]
    ring
  rw [hint, hIBP, Complex.normSq_eq_conj_mul_self]
  unfold torusFn
  ring

include hA hH in
/-- **Eigenvectors.** `(1 + ∂̄*∂̄)⁻¹ (mode k) = (1 + |cₖ|²)⁻¹ mode k`. -/
theorem resolvent_mode (k : Fin 2 → ℤ) :
    complexFibreIntegratedWeakResolvent 𝔛 P A H
        (complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k)) =
      (((1 + Complex.normSq (cst a b ε δ k))⁻¹ : ℝ) : ℂ) •
        complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k) :=
  resolvent_smooth_eigen 𝔛 P A H _ (Complex.normSq_nonneg _)
    (inner_dbar_mode_left a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH k)

/-! ### Orthonormality and completeness -/

theorem mFourierCoeff_mFourier (k l : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (⇑(UnitAddTorus.mFourier l)) k = if k = l then 1 else 0 := by
  rw [← UnitAddTorus.mFourierCoeff_toLp, ← UnitAddTorus.mFourierBasis_repr]
  have h : (UnitAddTorus.mFourier l).toLp 2 volume ℂ = UnitAddTorus.mFourierBasis l := by
    rw [UnitAddTorus.coe_mFourierBasis]
  rw [h, HilbertBasis.repr_apply_apply]
  exact orthonormal_iff_ite.mp UnitAddTorus.mFourierBasis.orthonormal k l

include hA hH in
theorem inner_mode_mode (k l : Fin 2 → ℤ) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k),
        complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H l)⟫_ℂ =
      b * (if k = l then 1 else 0) := by
  rw [inner_mode_left a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH]
  congr 1
  have : torusFn ε δ 𝔛 idx P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H l) =
      ⇑(UnitAddTorus.mFourier l) := by
    funext x; exact secU_mode a b hb ε δ 𝔛 idx hchart hcoeff P A H l x
  rw [this, mFourierCoeff_mFourier]

/-- The normalized modes `b^{-1/2} • mode k`. -/
def normalizedMode (k : Fin 2 → ℤ) : ComplexFibreLineL2 𝔛 P A H :=
  (((Real.sqrt b)⁻¹ : ℝ) : ℂ) •
    complexFibreLineL2Embedding 𝔛 P A H (mode a b hb ε δ 𝔛 idx hchart hcoeff P A H k)

include hb in
theorem sqrt_inv_sq : ((Real.sqrt b)⁻¹ : ℝ) * (Real.sqrt b)⁻¹ * b = 1 := by
  have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  have hs0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  field_simp
  linarith [hs]

include hA hH in
theorem orthonormal_normalizedMode :
    Orthonormal ℂ (normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H) := by
  rw [orthonormal_iff_ite]
  intro k l
  unfold normalizedMode
  rw [inner_smul_left, inner_smul_right, inner_mode_mode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH,
    Complex.conj_ofReal]
  have h := sqrt_inv_sq b hb
  split_ifs
  · rw [mul_one, ← mul_assoc]
    exact_mod_cast h
  · simp

include hA hH in
theorem inner_normalizedMode (k : Fin 2 → ℤ) (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k,
        complexFibreLineL2Embedding 𝔛 P A H s⟫_ℂ =
      (((Real.sqrt b)⁻¹ * b : ℝ) : ℂ) * UnitAddTorus.mFourierCoeff (torusFn ε δ 𝔛 idx P A H s) k := by
  unfold normalizedMode
  rw [inner_smul_left, inner_mode_left a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH,
    Complex.conj_ofReal]
  push_cast
  ring

include hchart hcoeff hA hH in
theorem norm_sq_emb (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖complexFibreLineL2Embedding 𝔛 P A H s‖ ^ 2 =
      b * ∫ x, ‖torusFn ε δ 𝔛 idx P A H s x‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, inner_emb a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH]
  have h : ∫ x : UnitAddTorus (Fin 2),
      star (secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H s) (tt x)) *
        secU ε δ 𝔛 idx (complexFibreLineEnergySectionEquiv 𝔛 P A H s) (tt x) =
      ((∫ x, ‖torusFn ε δ 𝔛 idx P A H s x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with x
    rw [Complex.star_def, Complex.conj_mul']
    unfold torusFn
    push_cast
    rfl
  rw [h]
  simp

include hA hH in
/-- **Parseval** for smooth sections. -/
theorem parseval_normalizedMode (s : ComplexFibreLineEnergySection 𝔛 P A H) :
    ∑' k, ‖⟪normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k,
        complexFibreLineL2Embedding 𝔛 P A H s⟫_ℂ‖ ^ 2 =
      ‖complexFibreLineL2Embedding 𝔛 P A H s‖ ^ 2 := by
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨torusFn ε δ 𝔛 idx P A H s, torusFn_continuous a b hb ε δ 𝔛 idx hchart hcoeff P A H s⟩
  have hpars := UnitAddTorus.hasSum_sq_mFourierCoeff (F.toLp 2 volume ℂ)
  simp only [UnitAddTorus.mFourierCoeff_toLp] at hpars
  have hint : ∫ t, ‖(F.toLp 2 volume ℂ) t‖ ^ 2 = ∫ t, ‖F t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (E := ℂ) (p := 2) (μ := volume) F] with t ht
    rw [ht]
  rw [hint] at hpars
  have hc : ∀ k, ‖⟪normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k,
      complexFibreLineL2Embedding 𝔛 P A H s⟫_ℂ‖ ^ 2 =
      b * ‖UnitAddTorus.mFourierCoeff (⇑F) k‖ ^ 2 := by
    intro k
    rw [inner_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH, norm_mul,
      Complex.norm_real, mul_pow]
    congr 1
    have hs : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
    have hs0 : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    rw [Real.norm_eq_abs, sq_abs]
    field_simp
    nlinarith [hs]
  simp_rw [hc]
  rw [tsum_mul_left, hpars.tsum_eq, norm_sq_emb a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH]
  rfl

include hA hH in
theorem closure_span_normalizedMode :
    (Submodule.span ℂ (Set.range (normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H))).topologicalClosure = ⊤ := by
  apply closure_span_eq_top_of_parseval (orthonormal_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH)
    (complexFibreLineL2Embedding_denseRange 𝔛 P A H)
  rintro _ ⟨s, rfl⟩
  exact parseval_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH s

/-- The Hilbert basis of AtlasPort's `L²` space formed by the normalized Fourier modes. -/
def torusModeBasis : HilbertBasis (Fin 2 → ℤ) ℂ (ComplexFibreLineL2 𝔛 P A H) :=
  HilbertBasis.mk (orthonormal_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH)
    (closure_span_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH).ge

theorem coe_torusModeBasis :
    ⇑(torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH) =
      normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H :=
  HilbertBasis.coe_mk _ _

/-- **The unitary** from AtlasPort's `L²` space of the torus line to `L²((ℝ/ℤ)²)`, sending the
normalized mode `êₖ` to the Fourier monomial `mFourierLp 2 k`. -/
def torusUnitary :
    ComplexFibreLineL2 𝔛 P A H ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2))) :=
  (torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH).repr.trans
    UnitAddTorus.mFourierBasis.repr.symm

theorem torusUnitary_mode (k : Fin 2 → ℤ) :
    torusUnitary a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH
        (normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k) =
      UnitAddTorus.mFourierLp 2 k := by
  classical
  unfold torusUnitary
  rw [LinearIsometryEquiv.trans_apply, ← coe_torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH,
    HilbertBasis.repr_self, ← UnitAddTorus.coe_mFourierBasis, HilbertBasis.repr_symm_single]

include hA hH in
theorem resolvent_normalizedMode (k : Fin 2 → ℤ) :
    complexFibreIntegratedWeakResolvent 𝔛 P A H
        (normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k) =
      (((1 + spinHalfIndexEigenvalue a b ε δ k / 4)⁻¹ : ℝ) : ℂ) •
        normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H k := by
  unfold normalizedMode
  rw [map_smul, resolvent_mode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH, normSq_cst a b hb,
    smul_comm]

include hchart hcoeff hA hH in
/-- **Spectrum identification on the flat torus.** -/
theorem torus_positiveSpectrumMatch :
    PositiveSpectrumMatch 𝔛 P A H (torusEigenvalue a b ε δ) 4 := by
  have h := positiveSpectrumMatch_of_hilbertBasis 𝔛 P A H
    (torusModeBasis a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH)
    (spinHalfIndexEigenvalue a b ε δ) (by norm_num : (0 : ℝ) < 4) (fun k => by
      rw [coe_torusModeBasis]
      exact resolvent_normalizedMode a b hb ε δ 𝔛 idx hchart hcoeff P A H hA hH k)
  exact h

end ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum

/-! ### The two named Props of `PaperJTorus.lean` -/

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.Torus

open ArithCoh.Archimedean.AtlasPort.PaperJ.TorusSpectrum ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface

variable (a b : ℝ) (hb : 0 < b)

/-- **`TorusScalarSpectrumIdentification`**, proved. -/
theorem torusScalarSpectrumIdentification : TorusScalarSpectrumIdentification a b hb := by
  unfold TorusScalarSpectrumIdentification
  refine torus_positiveSpectrumMatch a b hb false false (surfaceScalarAtlas (torusAtlas a b hb))
    (fun i => i) (fun _ => rfl) ?_ (surfaceScalarPartition (torusAtlas a b hb))
    (surfaceScalarArea (torusAtlas a b hb) (torusFlatMetric a b hb))
    (surfaceScalarMetric (torusAtlas a b hb)) (fun _ _ => rfl) (fun _ _ => rfl)
  intro i j z hz
  change scalarCoeff (torusAtlas a b hb).chart i j z = _
  rw [scalarCoeff_of_mem (torusAtlas a b hb).chart
    (show z ∈ (((torusAtlas a b hb).chart i).symm.trans ((torusAtlas a b hb).chart j)).source from hz)]
  simp [charExp, bit]

/-- **`TorusSpinSpectrumIdentification`**, proved (for every character `(ε, δ)`). -/
theorem torusSpinSpectrumIdentification (ε δ : Bool) :
    TorusSpinSpectrumIdentification a b hb ε δ := by
  unfold TorusSpinSpectrumIdentification
  refine torus_positiveSpectrumMatch a b hb ε δ (spinLineAtlas (torusSpin a b hb ε δ))
    (fun i => i) (fun _ => rfl) ?_ (spinAnalyticPartition (torusSpin a b hb ε δ))
    (spinAnalyticArea (torusSpin a b hb ε δ) (torusFlatMetric a b hb))
    (spinAnalyticMetric (torusSpin a b hb ε δ) (torusFlatMetric a b hb)) (fun _ _ => rfl)
    (torus_spin_metric_weight a b hb ε δ)
  intro i j z hz
  change spinLineCoeff (torusSpin a b hb ε δ) i j z = _
  rw [spinLineCoeff_of_mem _ i j hz]
  rfl

/-- **Normalization test (b), unconditional.** J of the flat torus with an even spin structure is
the branch's `jorgensonGenusOneA`, hence 0 (Theorem 8.2); the naive expression is `4 log 2`. -/
theorem flatTorusPaperJ_eq_uncond (c : SpinDoubleCoverKind) :
    flatTorusPaperJ a b hb c = jorgensonGenusOneA a b hb c ∧
    flatTorusPaperJ a b hb c = 0 ∧
    flatTorusNaiveJ a b hb c = 4 * Real.log 2 :=
  flatTorusPaperJ_eq a b hb c (torusScalarSpectrumIdentification a b hb)
    (torusSpinSpectrumIdentification a b hb _ _)

end ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
