module

public import RequestProject.Jorgenson.Surface.PaperJP1SpectrumIBP
public import RequestProject.Jorgenson.Surface.PaperJTorusSpectrumAbstract
public import RequestProject.Jorgenson.Surface.PaperJP1
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedDbarSmoothRegularity

/-!
# Smooth sections of line atlases on `P¹` as functions on `ℂ`

For a line atlas `𝔛` on `P¹ = OnePoint ℂ` whose charts are the two stereographic charts
(`𝔛.chart i = p1Chart (idx i)`, `idx` injective), the north chart `n₀` (`idx n₀ = false`, the
coordinate `z`) and the south chart `s₀` (`idx s₀ = true`, `w = 1/z`):

* `sum_integral`: **two-chart integration**. For chart densities `uᵢ` (transforming like
  `|dz|²`-densities, `u_S(w) = |w|^{-4} u_N(1/w)`) and any partition of unity subordinate to the
  charts, `∑ᵢ ∫ χᵢ uᵢ = ∫_ℂ u_N` (the point at `∞` is null), and `u_N` is integrable.
* `pairing_eq`, `formPairing_eq`: the AtlasPort `L²` pairings of smooth sections and of their
  `∂̄`'s are `∫_ℂ A_N H_N f̄ g` and `∫_ℂ H_N (∂̄f)‾ ∂̄g` of the north-chart coefficients.
* `coef_N_eq`, `dbar_N_eq`: the north coefficient and its `∂̄` in terms of the south ones,
  for a cocycle `g_NS(z) = c z^{-m}`.
* `eigen_pairing`: **the eigen-pairing identity**. If the north coefficient `f` of a smooth
  section `s` satisfies `∂̄(H_N (∂̄f)‾) = −λ A_N H_N f̄` pointwise on `ℂ`, then
  `⟪∂̄s, ∂̄v⟫ = λ ⟪s, v⟫` for every smooth section `v`: integration by parts on `ℂ`
  (`ibp_dbar`) with the decay at `∞` read off from the south chart (`decay_inv_pow`), `m ≤ 1`.
* `hilbertBasis_transfer`: an orthonormal family of smooth sections whose images under an
  inner-product-preserving map `Φ` to a Hilbert space `F` span a dense subspace of `F` spans a
  dense subspace of the AtlasPort `L²` space.
-/

@[expose] public noncomputable section

open Set Topology Filter MeasureTheory
open scoped ContDiff Manifold InnerProductSpace ComplexConjugate
open ArithCoh.Archimedean.AtlasPort.PaperJ.P1
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum

/-! ### Change of variables `w = 1/z` -/

theorem hasFDerivWithinAt_inv {z : ℂ} (hz : z ∈ ({0}ᶜ : Set ℂ)) :
    HasFDerivWithinAt (fun z : ℂ => z⁻¹) ((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ)) {0}ᶜ z :=
  (hasDerivAt_inv hz).complexToReal_fderiv.hasFDerivWithinAt

theorem image_inv_compl : (fun z : ℂ => z⁻¹) '' ({0}ᶜ : Set ℂ) = {0}ᶜ := by
  ext w
  simp only [mem_image, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact inv_ne_zero hz
  · intro hw; exact ⟨w⁻¹, inv_ne_zero hw, inv_inv w⟩

theorem abs_det_inv (z : ℂ) :
    |((-(z ^ 2)⁻¹) • (1 : ℂ →L[ℝ] ℂ)).det| = (‖z‖ ^ 4)⁻¹ := by
  rw [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_neg,
    Complex.normSq_inv, Complex.normSq_eq_norm_sq, norm_pow]
  ring

theorem normSq_neg_inv_sq (z : ℂ) : Complex.normSq (-(z ^ 2)⁻¹) = (‖z‖ ^ 4)⁻¹ := by
  rw [Complex.normSq_neg, Complex.normSq_inv, Complex.normSq_eq_norm_sq, norm_pow]; ring

theorem star_mul_mul_star (c a b : ℂ) : star (c * a) * (c * b) = (Complex.normSq c : ℂ) * (star a * b) := by
  rw [Complex.normSq_eq_conj_mul_self, star_mul', ← Complex.star_def]; ring

/-- `∫ g(w) dw = ∫ |z|^{-4} g(1/z) dz`. -/
theorem integral_inv (g : ℂ → ℂ) : ∫ w, g w = ∫ z, ((‖z‖ ^ 4)⁻¹ : ℝ) • g z⁻¹ := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : ℂ)).compl (fun z hz => hasFDerivWithinAt_inv hz)
    (inv_injective.injOn) g
  simp only [image_inv_compl, MeasureTheory.restrict_compl_singleton] at h
  simpa only [abs_det_inv] using h

theorem integrable_inv_iff (g : ℂ → ℂ) :
    Integrable g ↔ Integrable fun z => ((‖z‖ ^ 4)⁻¹ : ℝ) • g z⁻¹ := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_singleton (0 : ℂ)).compl (fun z hz => hasFDerivWithinAt_inv hz)
    (inv_injective.injOn) g
  simp only [image_inv_compl, IntegrableOn, MeasureTheory.restrict_compl_singleton] at h
  simpa only [abs_det_inv] using h

theorem contDiff_star_comp {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun z => star (g z) := by
  have e : (fun z => star (g z)) = Complex.conjCLE ∘ g := by
    funext z; simp
  rw [e]
  exact Complex.conjCLE.contDiff.comp hg

theorem div_pow_mono {C r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r) {j k : ℕ} (h : j ≤ k) :
    C / r ^ k ≤ C / r ^ j :=
  div_le_div_of_nonneg_left hC (pow_pos (by linarith) _) (pow_le_pow_right₀ hr h)

theorem fderiv_eq_of_ne {φ ψ : ℂ → ℂ} {z : ℂ} (hz : z ≠ 0) (h : ∀ w : ℂ, w ≠ 0 → φ w = ψ w) :
    fderiv ℝ φ z = fderiv ℝ ψ z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  exact h w hw

theorem norm_mul_apply_le (F : ℂ) (L : ℂ →L[ℝ] ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖F * L v‖ ≤ ‖F‖ * ‖L‖ := by
  rw [norm_mul]
  gcongr
  simpa [hv] using L.le_opNorm v

theorem norm_apply_mul_le (F : ℂ) (L : ℂ →L[ℝ] ℂ) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖L v * F‖ ≤ ‖L‖ * ‖F‖ := by
  rw [mul_comm, mul_comm ‖L‖]; exact norm_mul_apply_le F L hv

/-! ### Transfer of a Hilbert basis -/

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem parseval_hb {κ : Type*} (b : HilbertBasis κ ℂ F) (x : F) :
    ∑' k, ‖⟪b k, x⟫_ℂ‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := b.hasSum_inner_mul_inner x x
  have e : (fun k => ⟪x, b k⟫_ℂ * ⟪b k, x⟫_ℂ) = fun k => ((‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    funext k
    rw [← inner_conj_symm x (b k), Complex.conj_mul']
    push_cast; ring
  rw [e, inner_self_eq_norm_sq_to_K] at h
  push_cast at h
  have h' : HasSum (fun k => ‖⟪b k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    have h2 : HasSum (fun k => ((‖⟪b k, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; exact h
    exact Complex.hasSum_ofReal.mp h2
  exact h'.tsum_eq

/-- **Transfer.** An orthonormal family `emb ∘ σ` in `E`, with `emb` of dense range, whose images
`Φ ∘ σ` under an inner-product-preserving `Φ` have zero orthogonal complement in `F`, spans a
dense subspace of `E`. -/
theorem closure_span_transfer {S : Type*} (emb : S → E) (hD : DenseRange emb) (Φ : S → F)
    (hΦ : ∀ s s', ⟪Φ s, Φ s'⟫_ℂ = ⟪emb s, emb s'⟫_ℂ) {κ : Type*} (σ : κ → S)
    (horth : Orthonormal ℂ fun k => emb (σ k))
    (hcompl : ∀ h : F, (∀ k, ⟪Φ (σ k), h⟫_ℂ = 0) → h = 0) :
    (Submodule.span ℂ (Set.range fun k => emb (σ k))).topologicalClosure = ⊤ := by
  classical
  have hβ : Orthonormal ℂ fun k => Φ (σ k) := by
    rw [orthonormal_iff_ite] at horth ⊢
    intro k l; rw [hΦ]; exact horth k l
  have hsp : (Submodule.span ℂ (Set.range fun k => Φ (σ k)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro h hh
    apply hcompl h
    intro k
    exact Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self (f := fun k => Φ (σ k)) k)) hh
  let β := HilbertBasis.mkOfOrthogonalEqBot hβ hsp
  have hβe : ⇑β = fun k => Φ (σ k) := HilbertBasis.coe_mkOfOrthogonalEqBot hβ hsp
  apply TorusSpectrum.closure_span_eq_top_of_parseval horth hD
  rintro _ ⟨s, rfl⟩
  have h1 := parseval_hb β (Φ s)
  rw [hβe] at h1
  simp only [hΦ] at h1
  rw [h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr rfl]
  rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hΦ]

end Transfer

/-! ### Line atlases with the two stereographic charts -/

section Atlas

variable (𝔛 : LineAtlas ProjLine) (idx : 𝔛.ι → Bool) (hidx : Function.Injective idx)
  (hchart : ∀ i, 𝔛.chart i = p1Chart (idx i))

include hchart

theorem frameChart_eq (i : 𝔛.ι) : complexFibreLineFrameChart 𝔛 i = p1Chart (idx i) := hchart i

theorem target_eq (i : 𝔛.ι) : (complexFibreLineFrameChart 𝔛 i).target = univ := by
  rw [frameChart_eq 𝔛 idx hchart]
  cases idx i
  · exact chartN_target
  · exact chartS_target

theorem mem_target (i : 𝔛.ι) (z : ℂ) : z ∈ (complexFibreLineFrameChart 𝔛 i).target := by
  rw [target_eq 𝔛 idx hchart]; trivial

theorem trans_eq (i j : 𝔛.ι) :
    (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j) =
      transition p1Chart (idx i) (idx j) := by
  rw [frameChart_eq 𝔛 idx hchart, frameChart_eq 𝔛 idx hchart]; rfl

theorem mem_overlap (i j : 𝔛.ι) (z : ℂ) :
    z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)).source ↔
      (idx i = idx j ∨ z ≠ 0) := by
  rw [trans_eq 𝔛 idx hchart]; exact mem_transition_source _ _ z

theorem trans_apply_ne {i j : 𝔛.ι} (h : idx i ≠ idx j) {z : ℂ} (hz : z ≠ 0) :
    ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z = z⁻¹ := by
  rw [trans_eq 𝔛 idx hchart]; exact transition_ne_apply h hz

theorem deriv_trans_ne {i j : 𝔛.ι} (h : idx i ≠ idx j) {z : ℂ} (hz : z ≠ 0) :
    deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z =
      -(z ^ 2)⁻¹ := by
  rw [trans_eq 𝔛 idx hchart]; exact deriv_transition_ne h hz

theorem chart_symm_N {i : 𝔛.ι} (h : idx i = false) (z : ℂ) :
    (complexFibreLineFrameChart 𝔛 i).symm z = (z : ProjLine) := by
  rw [frameChart_eq 𝔛 idx hchart, h]; rfl

theorem chart_symm_S {i : 𝔛.ι} (h : idx i = true) {z : ℂ} (hz : z ≠ 0) :
    (complexFibreLineFrameChart 𝔛 i).symm z⁻¹ = (z : ProjLine) := by
  rw [frameChart_eq 𝔛 idx hchart, h]
  change chartS.symm z⁻¹ = _
  rw [chartS_symm_apply_ne (inv_ne_zero hz), _root_.inv_inv]

/-! ### Two-chart integration -/

variable (P : ComplexFibreFiniteFramePartition 𝔛)

theorem chartWeight_N {i : P.frames} (h : idx i.val = false) (z : ℂ) :
    complexFibrePartitionChartWeight 𝔛 P i z = P.weight i (z : ProjLine) := by
  rw [complexFibrePartitionChartWeight_apply 𝔛 P i (mem_target 𝔛 idx hchart _ z),
    chart_symm_N 𝔛 idx hchart h]

theorem chartWeight_S {i : P.frames} (h : idx i.val = true) {z : ℂ} (hz : z ≠ 0) :
    complexFibrePartitionChartWeight 𝔛 P i z⁻¹ = P.weight i (z : ProjLine) := by
  rw [complexFibrePartitionChartWeight_apply 𝔛 P i (mem_target 𝔛 idx hchart _ _),
    chart_symm_S 𝔛 idx hchart h hz]

theorem continuous_weight_coe (i : P.frames) :
    Continuous fun z : ℂ => P.weight i (z : ProjLine) := by
  have hc : Continuous (P.weight i) := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ (𝔛.chart i.val).source
    · have hs : ContinuousOn (fun z => P.weight i ((𝔛.chart i.val).symm z))
          (𝔛.chart i.val).target := (P.smooth i i.val).continuousOn
      have hc := (hs.continuousAt ((𝔛.chart i.val).open_target.mem_nhds
        ((𝔛.chart i.val).map_source hp))).comp ((𝔛.chart i.val).continuousAt hp)
      apply hc.congr
      filter_upwards [(𝔛.chart i.val).open_source.mem_nhds hp] with q hq
      simp only [Function.comp_apply, (𝔛.chart i.val).left_inv hq]
    · have : p ∉ tsupport (P.weight i) := fun h => hp (P.support i h)
      exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp this).symm
  exact hc.comp OnePoint.continuous_coe

variable (n₀ : 𝔛.ι) (hn₀ : idx n₀ = false)

include hidx hn₀ in
/-- One frame: `∫ χᵢ uᵢ = ∫ χᵢ(z) u_N(z) dz`, and the right side is integrable. -/
theorem frame_integral (u : 𝔛.ι → ℂ → ℂ)
    (hS : ∀ i, idx i = true → ∀ w : ℂ, w ≠ 0 → u i w = ((‖w‖ ^ 4)⁻¹ : ℝ) • u n₀ w⁻¹)
    (i : P.frames)
    (hint : Integrable fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z) :
    (∫ z, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z) =
        ∫ z : ℂ, (P.weight i (z : ProjLine) : ℂ) * u n₀ z ∧
      Integrable fun z : ℂ => (P.weight i (z : ProjLine) : ℂ) * u n₀ z := by
  cases hi : idx i.val
  · have he : i.val = n₀ := hidx (hi.trans hn₀.symm)
    have hfun : (fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z) =
        fun z : ℂ => (P.weight i (z : ProjLine) : ℂ) * u n₀ z := by
      funext z; rw [chartWeight_N 𝔛 idx hchart P hi, he]
    rw [hfun] at hint ⊢
    exact ⟨rfl, hint⟩
  · set g : ℂ → ℂ := fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z
    have hg : ∀ z : ℂ, z ≠ 0 → ((‖z‖ ^ 4)⁻¹ : ℝ) • g z⁻¹ = (P.weight i (z : ProjLine) : ℂ) * u n₀ z := by
      intro z hz
      simp only [g]
      rw [chartWeight_S 𝔛 idx hchart P hi hz, hS i.val hi z⁻¹ (inv_ne_zero hz), _root_.inv_inv]
      simp only [Complex.real_smul, norm_inv]
      have hz4 : (‖z‖ : ℂ) ≠ 0 := by
        exact_mod_cast (norm_pos_iff.mpr hz).ne'
      push_cast
      field_simp
    have hae : (fun z => ((‖z‖ ^ 4)⁻¹ : ℝ) • g z⁻¹) =ᵐ[volume]
        fun z : ℂ => (P.weight i (z : ProjLine) : ℂ) * u n₀ z := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
      exact hg z hz
    refine ⟨?_, ?_⟩
    · change ∫ z, g z = _
      rw [integral_inv]
      exact integral_congr_ae hae
    · exact (((integrable_inv_iff g).mp hint).congr hae)

include hidx hn₀ in
/-- **Two-chart integration**: `∑ᵢ ∫ χᵢ uᵢ = ∫_ℂ u_N`, and `u_N` is integrable. -/
theorem sum_integral (u : 𝔛.ι → ℂ → ℂ)
    (hS : ∀ i, idx i = true → ∀ w : ℂ, w ≠ 0 → u i w = ((‖w‖ ^ 4)⁻¹ : ℝ) • u n₀ w⁻¹)
    (hint : ∀ i : P.frames,
      Integrable fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z) :
    (∑ i : P.frames, ∫ z, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z) =
        ∫ z, u n₀ z ∧ Integrable (u n₀) := by
  have hfr := fun i => frame_integral 𝔛 idx hidx hchart P n₀ hn₀ u hS i (hint i)
  have hsum : (fun z => u n₀ z) = fun z : ℂ => ∑ i : P.frames, (P.weight i (z : ProjLine) : ℂ) * u n₀ z := by
    funext z
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one, one_mul]
  have hI : Integrable (u n₀) := by
    rw [show u n₀ = fun z => u n₀ z from rfl, hsum]
    exact integrable_finset_sum _ fun i _ => (hfr i).2
  refine ⟨?_, hI⟩
  simp_rw [fun i => (hfr i).1]
  rw [← integral_finset_sum _ fun i _ => (hfr i).2, ← hsum]

/-! ### The `L²` pairings -/

variable (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- North-chart coefficient. -/
abbrev coef (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) : ℂ :=
  complexFibreOriginalLineCoefficient 𝔛 f i z

/-- North-chart `∂̄`-coefficient. -/
abbrev dbarc (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) : ℂ :=
  complexFibreOriginalLineDbarCoefficient 𝔛 f i z

theorem weight_mul_normSq {i j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)).source) :
    A.weight i z * H.weight i z * Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z) =
      Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        (A.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
          (complexFibreLineFrameChart 𝔛 j)) z) *
          H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j)) z)) := by
  have h := complexFibreLineArea_density_invariant 𝔛 A H i j hz 1
  rw [mul_one, map_one, mul_one] at h
  rw [mul_assoc, h]

theorem metric_mul_normSq {i j : 𝔛.ι} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)).source) :
    H.weight i z * Complex.normSq (complexFibreLineFrameCoefficient 𝔛 i j z) =
      H.weight j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) := by
  have h := complexFibreLineMetric_normSq_invariant 𝔛 H i j z hz 1
  rwa [mul_one, map_one, mul_one] at h

include hidx hn₀ in
/-- **The AtlasPort `L²` pairing** is `∫_ℂ A_N H_N f̄ g`. -/
theorem pairing_eq (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H f g =
        ∫ z, ((A.weight n₀ z * H.weight n₀ z : ℝ) : ℂ) * (star (coef 𝔛 f n₀ z) * coef 𝔛 g n₀ z) ∧
      Integrable fun z =>
        ((A.weight n₀ z * H.weight n₀ z : ℝ) : ℂ) * (star (coef 𝔛 f n₀ z) * coef 𝔛 g n₀ z) := by
  set u : 𝔛.ι → ℂ → ℂ := fun i z =>
    ((A.weight i z * H.weight i z : ℝ) : ℂ) * (star (coef 𝔛 f i z) * coef 𝔛 g i z)
  have hS : ∀ i, idx i = true → ∀ w : ℂ, w ≠ 0 → u i w = ((‖w‖ ^ 4)⁻¹ : ℝ) • u n₀ w⁻¹ := by
    intro i hi w hw
    have hne : idx i ≠ idx n₀ := by rw [hi, hn₀]; decide
    have hz : w ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 n₀)).source := (mem_overlap 𝔛 idx hchart i n₀ w).mpr (Or.inr hw)
    have hw1 := weight_mul_normSq 𝔛 idx hchart A H hz
    rw [deriv_trans_ne 𝔛 idx hchart hne hw, trans_apply_ne 𝔛 idx hchart hne hw,
      normSq_neg_inv_sq] at hw1
    simp only [u, coef]
    rw [complexFibreOriginalLineCoefficient_transition 𝔛 f i n₀ hz,
      complexFibreOriginalLineCoefficient_transition 𝔛 g i n₀ hz,
      trans_apply_ne 𝔛 idx hchart hne hw, star_mul_mul_star, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, hw1]
    push_cast; ring
  have hint : ∀ i : P.frames,
      Integrable fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z := by
    intro i
    refine (complexFibreSupportedLinePairingDensity_integrable 𝔛 P A H f g i).congr
      (ae_of_all _ fun z => ?_)
    simp only [complexFibreSupportedLinePairingDensity, u, Complex.real_smul]
    push_cast; ring
  obtain ⟨h1, h2⟩ := sum_integral 𝔛 idx hidx hchart P n₀ hn₀ u hS hint
  refine ⟨?_, h2⟩
  rw [← h1]
  unfold complexFibreIntegratedLinePairing
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [complexFibreSupportedLinePairingDensity, u, Complex.real_smul]
  push_cast; ring

include hidx hn₀ in
/-- **The AtlasPort pairing of `∂̄`'s** is `∫_ℂ H_N (∂̄f)‾ ∂̄g`. -/
theorem formPairing_eq (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedFormPairing 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤ f)
        (complexFibreOpenLineDbar 𝔛 ⊤ g) =
      ∫ z, (H.weight n₀ z : ℂ) * (star (dbarc 𝔛 f n₀ z) * dbarc 𝔛 g n₀ z) := by
  set u : 𝔛.ι → ℂ → ℂ := fun i z =>
    (H.weight i z : ℂ) * (star (dbarc 𝔛 f i z) * dbarc 𝔛 g i z)
  have hS : ∀ i, idx i = true → ∀ w : ℂ, w ≠ 0 → u i w = ((‖w‖ ^ 4)⁻¹ : ℝ) • u n₀ w⁻¹ := by
    intro i hi w hw
    have hne : idx i ≠ idx n₀ := by rw [hi, hn₀]; decide
    have hz : w ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 n₀)).source := (mem_overlap 𝔛 idx hchart i n₀ w).mpr (Or.inr hw)
    have hw1 := metric_mul_normSq 𝔛 idx hchart H hz
    rw [trans_apply_ne 𝔛 idx hchart hne hw] at hw1
    simp only [u, dbarc]
    rw [complexFibreOriginalLineDbarCoefficient_transition 𝔛 f i n₀ hz,
      complexFibreOriginalLineDbarCoefficient_transition 𝔛 g i n₀ hz,
      trans_apply_ne 𝔛 idx hchart hne hw, deriv_trans_ne 𝔛 idx hchart hne hw,
      star_mul_mul_star, Complex.real_smul, ← hw1]
    have hs : ∀ a b : ℂ, star (a * star (-(w ^ 2)⁻¹)) * (b * star (-(w ^ 2)⁻¹)) =
        ((‖w‖ ^ 4)⁻¹ : ℝ) * (star a * b) := by
      intro a b
      rw [mul_comm a, mul_comm b, star_mul_mul_star, Complex.star_def, Complex.normSq_conj,
        normSq_neg_inv_sq]
    rw [hs]
    push_cast; ring
  have hint : ∀ i : P.frames,
      Integrable fun z => (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) * u i.val z := by
    intro i
    refine (complexFibreSupportedFormPairingDensity_integrable 𝔛 P H
      (complexFibreOpenLineDbar 𝔛 ⊤ f) (complexFibreOpenLineDbar 𝔛 ⊤ g) i).congr
      (ae_of_all _ fun z => ?_)
    simp only [complexFibreSupportedFormPairingDensity, u, complexFibreOriginalFormCoefficient_dbar,
      Complex.star_def, dbarc]
    ring
  obtain ⟨h1, -⟩ := sum_integral 𝔛 idx hidx hchart P n₀ hn₀ u hS hint
  rw [← h1]
  unfold complexFibreIntegratedFormPairing
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [complexFibreSupportedFormPairingDensity, u, complexFibreOriginalFormCoefficient_dbar,
    Complex.star_def, dbarc]
  ring

/-! ### Inner products of embedded sections -/

include hidx hn₀ in
theorem inner_emb (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H f, complexFibreLineL2Embedding 𝔛 P A H g⟫_ℂ =
      ∫ z, ((A.weight n₀ z * H.weight n₀ z : ℝ) : ℂ) *
        (star (coef 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H f) n₀ z) *
          coef 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H g) n₀ z) := by
  rw [complexFibreLineL2Embedding_inner]
  exact (pairing_eq 𝔛 idx hidx hchart P n₀ hn₀ A H _ _).1

include hidx hn₀ in
theorem integrable_inner_density (P : ComplexFibreFiniteFramePartition 𝔛) (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    Integrable fun z => ((A.weight n₀ z * H.weight n₀ z : ℝ) : ℂ) *
        (star (coef 𝔛 f n₀ z) * coef 𝔛 g n₀ z) :=
  (pairing_eq 𝔛 idx hidx hchart P n₀ hn₀ A H f g).2

include hidx hn₀ in
theorem inner_smoothDbar (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2SmoothDbar 𝔛 P H A f, complexFibreLineL2SmoothDbar 𝔛 P H A g⟫_ℂ =
      ∫ z, (H.weight n₀ z : ℂ) *
        (star (dbarc 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H f) n₀ z) *
          dbarc 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H g) n₀ z) := by
  change ⟪complexFibreSmoothFormToL2 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H f)),
    complexFibreSmoothFormToL2 𝔛 P H (complexFibreOpenLineDbar 𝔛 ⊤
      (complexFibreLineEnergySectionEquiv 𝔛 P A H g))⟫_ℂ = _
  rw [complexFibreSmoothFormToL2_inner]
  exact formPairing_eq 𝔛 idx hidx hchart P n₀ hn₀ H _ _

/-! ### Smoothness of the coefficients on all of `ℂ` -/

theorem coef_contDiff (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) :
    ContDiff ℝ ∞ (coef 𝔛 f i) := by
  have h := complexFibreOriginalLineCoefficient_contDiffOn 𝔛 f i
  rw [target_eq 𝔛 idx hchart] at h
  exact contDiffOn_univ.mp h

theorem dbarc_contDiff (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) :
    ContDiff ℝ ∞ (dbarc 𝔛 f i) := by
  have h := complexFibreOriginalFormCoefficient_contDiffOn 𝔛 (complexFibreOpenLineDbar 𝔛 ⊤ f) i
  rw [target_eq 𝔛 idx hchart] at h
  exact contDiffOn_univ.mp h

theorem metric_contDiff (i : 𝔛.ι) : ContDiff ℝ ∞ fun z => (H.weight i z : ℂ) := by
  have h := H.smooth i
  rw [target_eq 𝔛 idx hchart] at h
  exact Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp h)

theorem area_contDiff (i : 𝔛.ι) : ContDiff ℝ ∞ fun z => (A.weight i z : ℂ) := by
  have h := A.smooth i
  rw [target_eq 𝔛 idx hchart] at h
  exact Complex.ofRealCLM.contDiff.comp (contDiffOn_univ.mp h)

theorem dbarc_eq_localDbar (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    dbarc 𝔛 f i z = localDbar (coef 𝔛 f i) z :=
  complexFibreOriginalLineDbarCoefficient_eq_localDbar 𝔛 f i (mem_target 𝔛 idx hchart i z)

variable (s₀ : 𝔛.ι) (hs₀ : idx s₀ = true)

/-! ### Sections from a pair of smooth chart functions -/

theorem trans_apply_same {i j : 𝔛.ι} (h : idx i = idx j) (z : ℂ) :
    ((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z = z := by
  rw [trans_eq 𝔛 idx hchart, h]
  cases idx j
  · exact transition_NN z
  · exact transition_SS z

/-- The chart function `fN` (north) or `fS` (south). -/
def chartFn (fN fS : ℂ → ℂ) (i : 𝔛.ι) : ℂ → ℂ := if idx i then fS else fN

include hidx hn₀ hs₀ in
/-- A pair of smooth functions `fN`, `fS` on `ℂ` with `fN(z) = g_NS(z) fS(1/z)` is a smooth
section. -/
def mkSec (fN fS : ℂ → ℂ) (hN : ContDiff ℝ ∞ fN) (hS : ContDiff ℝ ∞ fS)
    (hrel : ∀ z : ℂ, z ≠ 0 → fN z = 𝔛.coeff n₀ s₀ z * fS z⁻¹) :
    complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  ⟨fun i z => chartFn 𝔛 idx fN fS i z.val, by
    refine ⟨fun i => ⟨chartFn 𝔛 idx fN fS i, ?_, fun z => rfl⟩, ?_⟩
    · unfold chartFn; split_ifs
      · exact hS.contDiffOn
      · exact hN.contDiffOn
    intro i j z hz
    change chartFn 𝔛 idx fN fS i z = 𝔛.coeff i j z *
      chartFn 𝔛 idx fN fS j (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z)
    have hz' : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source := ⟨hz.1.1, hz.2.1⟩
    by_cases hij : idx i = idx j
    · have he : i = j := hidx hij
      subst he
      rw [trans_apply_same 𝔛 idx hchart rfl, 𝔛.coeff_self i z hz.1.1, one_mul]
    · have hz0 : z ≠ 0 := ((mem_overlap 𝔛 idx hchart i j z).mp hz').resolve_left hij
      rw [trans_apply_ne 𝔛 idx hchart hij hz0]
      cases hi : idx i
      · have hj : idx j = true := by rw [hi] at hij; revert hij; cases idx j <;> simp
        have e1 : i = n₀ := hidx (hi.trans hn₀.symm)
        have e2 : j = s₀ := hidx (hj.trans hs₀.symm)
        subst e1 e2
        simp only [chartFn, hi, hj, Bool.false_eq_true, ↓reduceIte]
        exact hrel z hz0
      · have hj : idx j = false := by rw [hi] at hij; revert hij; cases idx j <;> simp
        have e1 : i = s₀ := hidx (hi.trans hs₀.symm)
        have e2 : j = n₀ := hidx (hj.trans hn₀.symm)
        subst e1 e2
        simp only [chartFn, hi, hj, Bool.false_eq_true, ↓reduceIte]
        have hc := 𝔛.coeff_comp i j i z hz' ((𝔛.chart i).map_target hz.1.1)
        rw [𝔛.coeff_self i z hz.1.1] at hc
        have ht : ((𝔛.chart i).symm.trans (𝔛.chart j)) z = z⁻¹ :=
          trans_apply_ne 𝔛 idx hchart hij hz0
        rw [ht] at hc
        rw [hrel z⁻¹ (inv_ne_zero hz0), _root_.inv_inv, ← mul_assoc, hc, one_mul]⟩

include hidx hn₀ hs₀ in
theorem coef_mkSec (fN fS : ℂ → ℂ) (hN : ContDiff ℝ ∞ fN) (hS : ContDiff ℝ ∞ fS)
    (hrel : ∀ z : ℂ, z ≠ 0 → fN z = 𝔛.coeff n₀ s₀ z * fS z⁻¹) :
    coef 𝔛 (mkSec 𝔛 idx hidx hchart n₀ hn₀ s₀ hs₀ fN fS hN hS hrel) n₀ = fN := by
  classical
  funext z
  simp only [coef, complexFibreOriginalLineCoefficient, dif_pos (mem_target 𝔛 idx hchart n₀ z)]
  change chartFn 𝔛 idx fN fS n₀ z = fN z
  simp only [chartFn, hn₀, Bool.false_eq_true, ↓reduceIte]

/-! ### The north chart in terms of the south chart -/

variable (c : ℂ) (m : ℕ)
  (hκ : ∀ z : ℂ, z ≠ 0 → 𝔛.coeff n₀ s₀ z = c * z⁻¹ ^ m)

include hn₀ hs₀ hκ in
theorem coef_N_eq (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) {z : ℂ} (hz : z ≠ 0) :
    coef 𝔛 f n₀ z = (c * coef 𝔛 f s₀ z⁻¹) * z⁻¹ ^ m := by
  have hne : idx n₀ ≠ idx s₀ := by rw [hn₀, hs₀]; decide
  have hz' := (mem_overlap 𝔛 idx hchart n₀ s₀ z).mpr (Or.inr hz)
  simp only [coef]
  rw [complexFibreOriginalLineCoefficient_transition 𝔛 f n₀ s₀ hz',
    trans_apply_ne 𝔛 idx hchart hne hz]
  change 𝔛.coeff n₀ s₀ z * _ = _
  rw [hκ z hz]; ring

include hn₀ hs₀ hκ in
theorem Fdb_eq (hc : c ≠ 0) (hm : m ≤ 2) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ≠ 0) :
    (H.weight n₀ z : ℂ) * star (dbarc 𝔛 f n₀ z) =
      (-(c⁻¹) * ((H.weight s₀ z⁻¹ : ℂ) * star (dbarc 𝔛 f s₀ z⁻¹))) * z⁻¹ ^ (2 - m) := by
  have hne : idx n₀ ≠ idx s₀ := by rw [hn₀, hs₀]; decide
  have hz' := (mem_overlap 𝔛 idx hchart n₀ s₀ z).mpr (Or.inr hz)
  have key := metric_mul_normSq 𝔛 idx hchart H hz'
  rw [trans_apply_ne 𝔛 idx hchart hne hz] at key
  change H.weight n₀ z * Complex.normSq (𝔛.coeff n₀ s₀ z) = _ at key
  rw [hκ z hz] at key
  simp only [dbarc]
  rw [complexFibreOriginalLineDbarCoefficient_transition 𝔛 f n₀ s₀ hz',
    trans_apply_ne 𝔛 idx hchart hne hz, deriv_trans_ne 𝔛 idx hchart hne hz, ← key]
  change (H.weight n₀ z : ℂ) * star (𝔛.coeff n₀ s₀ z * _) = _
  rw [hκ z hz]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
  have hpow : z⁻¹ ^ m * z⁻¹ ^ (2 - m) = (z ^ 2)⁻¹ := by
    rw [← pow_add, inv_pow]; congr 2; omega
  have hcc : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  rw [star_mul' (c * z⁻¹ ^ m), star_mul' (complexFibreOriginalLineDbarCoefficient 𝔛 f s₀ z⁻¹),
    star_star]
  set X := star (c * z⁻¹ ^ m)
  set D := complexFibreOriginalLineDbarCoefficient 𝔛 f s₀ z⁻¹
  linear_combination ((H.weight n₀ z : ℂ) * X * star D) * hpow +
    ((H.weight n₀ z : ℂ) * X * star D * z⁻¹ ^ m * z⁻¹ ^ (2 - m)) * hcc

include hidx hn₀ hs₀ hκ in
/-- **The eigen-pairing identity.** If the north coefficient `f` of a smooth section `s`
satisfies `∂̄(H_N (∂̄f)‾) = −λ A_N H_N f̄` on `ℂ`, then `⟪∂̄s, ∂̄v⟫ = λ ⟪s, v⟫` for every smooth
section `v` (cocycle `g_NS = c z^{-m}`, `m ≤ 1`). -/
theorem eigen_pairing (hc : c ≠ 0) (hm : m ≤ 1) (s : ComplexFibreLineEnergySection 𝔛 P A H)
    (lam : ℝ)
    (heig : ∀ z, localDbar (fun z => (H.weight n₀ z : ℂ) *
        star (dbarc 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H s) n₀ z)) z =
      -(lam : ℂ) * (((A.weight n₀ z * H.weight n₀ z : ℝ) : ℂ) *
        star (coef 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H s) n₀ z)))
    (v : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2SmoothDbar 𝔛 P H A s, complexFibreLineL2SmoothDbar 𝔛 P H A v⟫_ℂ =
      (lam : ℂ) * ⟪complexFibreLineL2Embedding 𝔛 P A H s,
        complexFibreLineL2Embedding 𝔛 P A H v⟫_ℂ := by
  set S := complexFibreLineEnergySectionEquiv 𝔛 P A H s
  set V := complexFibreLineEnergySectionEquiv 𝔛 P A H v
  set F : ℂ → ℂ := fun z => (H.weight n₀ z : ℂ) * star (dbarc 𝔛 S n₀ z) with hFdef
  set G : ℂ → ℂ := coef 𝔛 V n₀ with hGdef
  have hFs : ContDiff ℝ ∞ F :=
    (metric_contDiff 𝔛 idx hchart H n₀).mul (contDiff_star_comp (dbarc_contDiff 𝔛 idx hchart S n₀))
  have hGs : ContDiff ℝ ∞ G := coef_contDiff 𝔛 idx hchart V n₀
  set ψG : ℂ → ℂ := fun w => c * coef 𝔛 V s₀ w
  set ψF : ℂ → ℂ := fun w => -(c⁻¹) * ((H.weight s₀ w : ℂ) * star (dbarc 𝔛 S s₀ w))
  have hψG : ContDiff ℝ 1 ψG := (contDiff_const.mul (coef_contDiff 𝔛 idx hchart V s₀)).of_le (by simp)
  have hψF : ContDiff ℝ 1 ψF := (contDiff_const.mul ((metric_contDiff 𝔛 idx hchart H s₀).mul
    (contDiff_star_comp (dbarc_contDiff 𝔛 idx hchart S s₀)))).of_le (by simp)
  have hGe : ∀ w : ℂ, w ≠ 0 → G w = ψG w⁻¹ * w⁻¹ ^ m := fun w hw =>
    coef_N_eq 𝔛 idx hchart n₀ hn₀ s₀ hs₀ c m hκ V hw
  have hFe : ∀ w : ℂ, w ≠ 0 → F w = ψF w⁻¹ * w⁻¹ ^ (2 - m) := fun w hw =>
    Fdb_eq 𝔛 idx hchart n₀ hn₀ H s₀ hs₀ c m hκ hc (by omega) S hw
  obtain ⟨CG, hCG0, hCG⟩ := decay_inv_pow hψG m
  obtain ⟨CF, hCF0, hCF⟩ := decay_inv_pow hψF (2 - m)
  have hz0 : ∀ z : ℂ, 1 ≤ ‖z‖ → z ≠ 0 := fun z hz h => by rw [h, norm_zero] at hz; linarith
  have bG : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖G z‖ ≤ CG / ‖z‖ ^ m := fun z hz => by
    rw [hGe z (hz0 z hz)]; exact (hCG z hz).1
  have bF : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖F z‖ ≤ CF / ‖z‖ ^ (2 - m) := fun z hz => by
    rw [hFe z (hz0 z hz)]; exact (hCF z hz).1
  have bDG : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖fderiv ℝ G z‖ ≤ 2 * CG / ‖z‖ ^ 2 := fun z hz => by
    rw [fderiv_eq_of_ne (hz0 z hz) hGe]
    refine (hCG z hz).2.trans ?_
    have hr : 0 < ‖z‖ := by linarith
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · norm_num
      simp only [div_eq_mul_inv] at ⊢
      nlinarith [inv_pos.mpr (pow_pos hr 2)]
    · have h3 : 1 / ‖z‖ ^ 3 ≤ 1 / ‖z‖ ^ 2 := div_pow_mono zero_le_one hz (by norm_num)
      norm_num at h3 ⊢
      simp only [div_eq_mul_inv] at h3 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h3 hCG0]
  have bDF : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖fderiv ℝ F z‖ ≤ 3 * CF / ‖z‖ ^ (3 - m) := fun z hz => by
    rw [fderiv_eq_of_ne (hz0 z hz) hFe]
    refine (hCF z hz).2.trans ?_
    have hr : 0 < ‖z‖ := by linarith
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have h3 : 1 / ‖z‖ ^ 4 ≤ 1 / ‖z‖ ^ 3 := div_pow_mono zero_le_one hz (by norm_num)
      norm_num at h3 ⊢
      simp only [div_eq_mul_inv] at h3 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h3 hCF0]
    · have h3 : 1 / ‖z‖ ^ 3 ≤ 1 / ‖z‖ ^ 2 := div_pow_mono zero_le_one hz (by norm_num)
      norm_num at h3 ⊢
      simp only [div_eq_mul_inv] at h3 ⊢
      nlinarith [mul_le_mul_of_nonneg_left h3 hCF0, mul_nonneg hCF0 (inv_nonneg.mpr (pow_nonneg hr.le 2))]
  have hr2 : (Module.finrank ℝ ℂ : ℝ) < (3 : ℕ) := by rw [Complex.finrank_real_complex]; norm_num
  have hFDG : ∀ v : ℂ, ‖v‖ = 1 → Integrable fun z => F z * fderiv ℝ G z v := by
    intro v hv
    refine integrable_of_decay (n := 3) ?_ hr2 (C := CF * (2 * CG)) fun z hz => ?_
    · exact hFs.continuous.mul ((hGs.continuous_fderiv (by simp)).clm_apply continuous_const)
    · refine (norm_mul_apply_le _ _ hv).trans ?_
      have hr : 0 < ‖z‖ := by linarith
      have e1 : CF / ‖z‖ ^ (2 - m) ≤ CF / ‖z‖ := by
        simpa using div_pow_mono hCF0 hz (show 1 ≤ 2 - m by omega)
      calc ‖F z‖ * ‖fderiv ℝ G z‖ ≤ (CF / ‖z‖) * (2 * CG / ‖z‖ ^ 2) :=
            mul_le_mul ((bF z hz).trans e1) (bDG z hz) (norm_nonneg _) (by positivity)
        _ = CF * (2 * CG) / ‖z‖ ^ 3 := by field_simp
  have hDFG : ∀ v : ℂ, ‖v‖ = 1 → Integrable fun z => fderiv ℝ F z v * G z := by
    intro v hv
    refine integrable_of_decay (n := 3) ?_ hr2 (C := 3 * CF * CG) fun z hz => ?_
    · exact ((hFs.continuous_fderiv (by simp)).clm_apply continuous_const).mul hGs.continuous
    · refine (norm_apply_mul_le _ _ hv).trans ?_
      have hr : 0 < ‖z‖ := by linarith
      calc ‖fderiv ℝ F z‖ * ‖G z‖ ≤ (3 * CF / ‖z‖ ^ (3 - m)) * (CG / ‖z‖ ^ m) :=
            mul_le_mul (bDF z hz) (bG z hz) (norm_nonneg _) (by positivity)
        _ = 3 * CF * CG / ‖z‖ ^ 3 := by
          rw [div_mul_div_comm, ← pow_add, show 3 - m + m = 3 by omega]
  have hFG : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖F z * G z‖ ≤ CF * CG / ‖z‖ ^ 2 := fun z hz => by
    rw [norm_mul]
    have hr : 0 < ‖z‖ := by linarith
    calc ‖F z‖ * ‖G z‖ ≤ (CF / ‖z‖ ^ (2 - m)) * (CG / ‖z‖ ^ m) :=
          mul_le_mul (bF z hz) (bG z hz) (norm_nonneg _) (by positivity)
      _ = CF * CG / ‖z‖ ^ 2 := by
        rw [div_mul_div_comm, ← pow_add, show 2 - m + m = 2 by omega]
  have hIBP := ibp_dbar (hFs.differentiable (by simp)) (hGs.differentiable (by simp))
    (hFDG 1 (by simp)) (hFDG Complex.I (by simp)) (hDFG 1 (by simp)) (hDFG Complex.I (by simp)) hFG
  rw [inner_smoothDbar 𝔛 idx hidx hchart P n₀ hn₀ A H, inner_emb 𝔛 idx hidx hchart P n₀ hn₀ A H,
    ← integral_const_mul]
  have e1 : (fun z => (H.weight n₀ z : ℂ) * (star (dbarc 𝔛 S n₀ z) * dbarc 𝔛 V n₀ z)) =
      fun z => F z * localDbar G z := by
    funext z; rw [dbarc_eq_localDbar 𝔛 idx hchart V n₀ z]; simp only [F, G]; ring
  rw [e1, hIBP, ← integral_neg]
  congr 1; funext z
  rw [heig z]; simp only [G]; ring

end Atlas

end ArithCoh.Archimedean.AtlasPort.PaperJ.P1Spectrum
