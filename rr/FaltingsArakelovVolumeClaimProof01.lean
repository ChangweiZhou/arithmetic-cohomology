import FaltingsArakelovVolumeJointRegularityProof03

/-! # MJR (3), part 1: the smoothed Green function `g̃_n = K_n * g * K_n`

For the constructed kernels `arakelovSmoothingKernels`:
* `arakelovClaim_double_eq`, `arakelovClaim_outer_integrable`: `g̃_n(P, Q)` is the integral of
  `K_n(P, x) · I_n(Q, x)`, with `I_n(Q, x) = ∫ g(x, y) K_n(Q, y) dμ(y)` a.e. equal to the real
  part of `𝒢 K_n(Q, ·)` (`arakelovScalarGreenOperator_kernel_L2`), hence integrable;
* `arakelovClaim_inner_le`, `arakelovClaim_smoothed_le`: both are `≤ M` if `log G ≤ M`;
* `arakelovClaim_log_average`: averaging `log |z - Φ y|` against `K_n(Q, ·)` is the planar
  average over the chart disc (the density cancels);
* `arakelovClaim_planar_lower`: the local inequality `arakelovLogConvolution_lower`, for these
  disc averages, uniformly in the pole;
* `arakelovClaim_support_shrink`: the supports shrink uniformly near every point.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovClaim1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovClaim1PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovClaim1PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovClaim1PointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local notation "Φ" i => complexFibreLineFrameChart C σ hSmooth O (Subtype.val i)
local notation "Fr[" p "]" => arakelovSmoothingFrame C σ hSmooth P p
local notation "δ[" i "]" => arakelovSmoothingDelta C σ hSmooth P i
local notation "Kr" => arakelovSmoothingKernel C σ hSmooth P A

theorem arakelovClaim_kernel_norm_le (n : ℕ) (p q : Pt) :
    ‖Kr n p q‖ ≤ arakelovSmoothingBound C σ hSmooth P A * ((n : ℝ) + 1) ^ 2 := by
  rw [Real.norm_of_nonneg (arakelovSmoothingKernel_nonneg C σ hSmooth P A n p q)]
  exact arakelovSmoothingKernel_le C σ hSmooth P A n p q

/-- The planar disc kernel of `K_n(Q, ·)` in the chart of `Q`. -/
def arakelovClaimPlanar (n : ℕ) (q : Pt) : ℂ → ℝ :=
  (ball ((Φ Fr[q]) q) (δ[Fr[q]] / ((n : ℝ) + 1))).indicator
    fun _ => ((n : ℝ) + 1) ^ 2 / (Real.pi * δ[Fr[q]] ^ 2)

theorem arakelovClaimPlanar_nonneg (n : ℕ) (q : Pt) (w : ℂ) :
    0 ≤ arakelovClaimPlanar C σ hSmooth P n q w :=
  Set.indicator_nonneg (fun _ _ => by
    have := arakelovSmoothingDelta_pos C σ hSmooth P Fr[q]; positivity) _

theorem arakelovClaimPlanar_measurable (n : ℕ) (q : Pt) :
    Measurable (arakelovClaimPlanar C σ hSmooth P n q) :=
  measurable_const.indicator measurableSet_ball

theorem arakelovClaimPlanar_integral (n : ℕ) (q : Pt) :
    (∫ w, arakelovClaimPlanar C σ hSmooth P n q w) = 1 := by
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P Fr[q]
  have hr0 : 0 < δ[Fr[q]] / ((n : ℝ) + 1) := by positivity
  rw [arakelovClaimPlanar, integral_indicator_const _ measurableSet_ball, Measure.real,
    Complex.volume_ball, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
  field_simp

/-- The chart density cancels: `A · profile` is the planar disc kernel. -/
theorem arakelovClaim_density_mul (n : ℕ) (q : Pt) (w : ℂ)
    (hw : w ∈ closedBall ((Φ Fr[q]) q) (δ[Fr[q]] / ((n : ℝ) + 1))) :
    A.weight (Fr[q]).val w * arakelovSmoothingProfile C σ hSmooth P A Fr[q] n ((Φ Fr[q]) q) w =
      arakelovClaimPlanar C σ hSmooth P n q w := by
  have hsub := (arakelovSmoothing_closedBall_subset C σ hSmooth P q
    (arakelovSmoothing_radius_le C σ hSmooth P q n)).trans
    (arakelovSmoothingDelta_subset C σ hSmooth P Fr[q])
  have hA := A.positive (Fr[q]).val w (hsub hw)
  unfold arakelovSmoothingProfile arakelovClaimPlanar
  by_cases hb : w ∈ ball ((Φ Fr[q]) q) (δ[Fr[q]] / ((n : ℝ) + 1))
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
    field_simp
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, mul_zero]

/-- **Averages of `log |z - Φ y|` against `K_n(Q, ·)` are planar disc averages.** -/
theorem arakelovClaim_log_average (n : ℕ) (q : Pt) (z : ℂ) :
    Integrable (fun y => Real.log ‖z - (Φ Fr[q]) y‖ * Kr n q y) μA ∧
      (∫ y, Real.log ‖z - (Φ Fr[q]) y‖ * Kr n q y ∂μA) =
        ∫ w, Real.log ‖z - w‖ * arakelovClaimPlanar C σ hSmooth P n q w := by
  set j := Fr[q]
  set z0 := (Φ j) q
  set r := δ[j] / ((n : ℝ) + 1) with hr
  set prof := arakelovSmoothingProfile C σ hSmooth P A j n z0
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P j
  have hr0 : 0 < r := by positivity
  have hpm : Measurable prof := arakelovSmoothingProfile_measurable C σ hSmooth P A q n
  have hpb := arakelovSmoothingProfile_bounds C σ hSmooth P A q n
  have hps : ∀ w, r ≤ ‖w - z0‖ → prof w = 0 := fun w hw => by
    simp only [prof, arakelovSmoothingProfile]
    exact Set.indicator_of_notMem (by rw [mem_ball, dist_eq_norm]; linarith) _
  let gR : ℂ → ℝ := fun w => Real.log ‖z - w‖ * prof w
  have hgR : Integrable gR := arakelovLogNorm_mul_integrable z z0 prof hpm.aestronglyMeasurable
    (fun w => (hpb w).1) (fun w => (hpb w).2) hps
  let gC : ℂ → ℂ := fun w => ((gR w : ℝ) : ℂ)
  have hgm : Measurable gC := Complex.measurable_ofReal.comp
    ((Real.measurable_log.comp (measurable_const.sub measurable_id).norm).mul hpm)
  have hgi : Integrable gC := hgR.ofReal
  have hSt : closedBall z0 r ⊆ (Φ j).target :=
    (arakelovSmoothing_closedBall_subset C σ hSmooth P q
      (arakelovSmoothing_radius_le C σ hSmooth P q n)).trans
      (arakelovSmoothingDelta_subset C σ hSmooth P j)
  have hgz : ∀ w, w ∉ closedBall z0 r → gC w = 0 := fun w hw => by
    have : prof w = 0 := hps w (by rw [mem_closedBall, dist_eq_norm, not_le] at hw; exact hw.le)
    simp only [gC, gR, this, mul_zero, Complex.ofReal_zero]
  have hext : complexFibreBorelChartExtension C σ hSmooth O j.val gC =
      fun y => ((Real.log ‖z - (Φ j) y‖ * Kr n q y : ℝ) : ℂ) := by
    funext y
    by_cases hy : y ∈ (Φ j).source
    · rw [complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hy,
        arakelovSmoothingKernel_apply, if_pos hy]
    · rw [complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hy,
        arakelovSmoothingKernel_apply, if_neg hy, mul_zero, Complex.ofReal_zero]
  have hint := complexFibreBorelChartExtension_integrable C σ hSmooth O P A j.val gC hgm hgi
    (closedBall z0 r) (isCompact_closedBall _ _) hSt hgz
  have hval := complexFibreBorelChartExtension_integral C σ hSmooth O P A j.val gC hgm hgi
    (closedBall z0 r) (isCompact_closedBall _ _) hSt hgz
  rw [hext] at hint hval
  refine ⟨hint.re, ?_⟩
  have h1 : (∫ y, Real.log ‖z - (Φ j) y‖ * Kr n q y ∂μA) =
      (∫ y, ((Real.log ‖z - (Φ j) y‖ * Kr n q y : ℝ) : ℂ) ∂μA).re := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have h2 : (fun w => (A.weight j.val w : ℂ) * gC w) =
      fun w => ((Real.log ‖z - w‖ * arakelovClaimPlanar C σ hSmooth P n q w : ℝ) : ℂ) := by
    funext w
    by_cases hw : w ∈ closedBall z0 r
    · simp only [gC, gR]
      rw [← arakelovClaim_density_mul C σ hSmooth P A n q w hw]
      push_cast; ring
    · have hp0 : arakelovClaimPlanar C σ hSmooth P n q w = 0 := by
        unfold arakelovClaimPlanar
        exact Set.indicator_of_notMem (fun h => hw (ball_subset_closedBall h)) _
      rw [hgz w hw, hp0, mul_zero, mul_zero, Complex.ofReal_zero]
  rw [h1, hval, h2, integral_complex_ofReal, Complex.ofReal_re]

/-! ### The local inequality for the disc kernels -/

/-- **`arakelovLogConvolution_lower` for the disc kernels of `K_n`, uniformly in the pole.** -/
theorem arakelovClaim_planar_lower (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (q : Pt) (z : ℂ), z ≠ (Φ Fr[q]) q →
      ‖z - (Φ Fr[q]) q‖ ≤ (2 : ℝ) ^ (-1 / ε) →
      -ε + Real.log ‖z - (Φ Fr[q]) q‖ ≤
        (1 - ε) * ∫ w, Real.log ‖z - w‖ * arakelovClaimPlanar C σ hSmooth P n q w := by
  obtain ⟨N₀, hN₀⟩ := arakelovLogConvolution_lower ε hε0 hε1 2 (by norm_num)
  set Δ : ℝ := ∑ i : P.frames, δ[i] with hΔ
  have hδle : ∀ i : P.frames, δ[i] ≤ Δ := fun i =>
    Finset.single_le_sum (fun j _ => (arakelovSmoothingDelta_pos C σ hSmooth P j).le)
      (Finset.mem_univ i)
  obtain ⟨N, hN⟩ := exists_nat_gt (Δ * ((N₀ : ℝ) + 2))
  refine ⟨N, fun n hn q z hz hzt => ?_⟩
  set δ := δ[Fr[q]]
  have hδ := arakelovSmoothingDelta_pos C σ hSmooth P Fr[q]
  have hΔ0 : 0 < Δ := hδ.trans_le (hδle _)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set m : ℕ := ⌊((n : ℝ) + 1) / δ⌋₊ with hm
  have hratio : (N₀ : ℝ) + 2 ≤ ((n : ℝ) + 1) / δ := by
    rw [le_div_iff₀ hδ]
    have h1 : Δ * ((N₀ : ℝ) + 2) < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h2 : δ * ((N₀ : ℝ) + 2) ≤ Δ * ((N₀ : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (hδle _) (by positivity)
    linarith
  have hm1 : ((n : ℝ) + 1) / δ < m + 1 := Nat.lt_floor_add_one _
  have hm2 : (m : ℝ) ≤ ((n : ℝ) + 1) / δ := Nat.floor_le (by positivity)
  have hmN : N₀ ≤ m := by
    have : (N₀ : ℝ) < m + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hm0 : (0 : ℝ) < m := by linarith
  have hmhalf : ((n : ℝ) + 1) / δ ≤ 2 * m := by linarith
  refine hN₀ m hmN ((Φ Fr[q]) q) z (arakelovClaimPlanar C σ hSmooth P n q)
    (arakelovClaimPlanar_measurable C σ hSmooth P n q).aestronglyMeasurable
    (arakelovClaimPlanar_nonneg C σ hSmooth P n q) (arakelovClaimPlanar_integral C σ hSmooth P n q)
    (fun w hw => ?_) (fun w => ?_) hz hzt
  · unfold arakelovClaimPlanar
    refine Set.indicator_of_notMem ?_ _
    rw [mem_ball, dist_eq_norm, not_lt]
    refine le_trans ?_ hw
    rw [div_le_div_iff₀ hn1 hm0, one_mul]
    rw [le_div_iff₀ hδ] at hm2
    linarith
  · unfold arakelovClaimPlanar
    by_cases hw : w ∈ ball ((Φ Fr[q]) q) (δ / ((n : ℝ) + 1))
    · rw [Set.indicator_of_mem hw]
      have hsq : (((n : ℝ) + 1) / δ) ^ 2 ≤ (2 * m) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hmhalf 2
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have heq : ((n : ℝ) + 1) ^ 2 / (Real.pi * δ ^ 2) = (((n : ℝ) + 1) / δ) ^ 2 / Real.pi := by
        field_simp
      rw [heq, div_le_iff₀ (by positivity)]
      nlinarith
    · rw [Set.indicator_of_notMem hw]; positivity

/-! ### Uniform shrinking of the supports -/

theorem arakelovClaim_support_shrink_frame (p₀ : Pt) {U : Set Pt} (hU : U ∈ 𝓝 p₀)
    (i : P.frames) :
    ∃ W ∈ 𝓝 p₀, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p ∈ W, Fr[p] = i → ∀ x, Kr n p x ≠ 0 → x ∈ U := by
  by_cases h : p₀ ∈ tsupport (P.weight i)
  · have hs : p₀ ∈ (Φ i).source := P.support i h
    have ht : (Φ i) p₀ ∈ (Φ i).target := (Φ i).map_source hs
    have hc : (Φ i).symm ⁻¹' U ∈ 𝓝 ((Φ i) p₀) :=
      ((Φ i).continuousAt_symm ht).preimage_mem_nhds (by rwa [(Φ i).left_inv hs])
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hc
    have hδ := arakelovSmoothingDelta_pos C σ hSmooth P i
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * δ[i] / ε)
    refine ⟨(Φ i).source ∩ (Φ i) ⁻¹' ball ((Φ i) p₀) (ε / 2),
      ((Φ i).continuousOn.isOpen_inter_preimage (Φ i).open_source isOpen_ball).mem_nhds
        ⟨hs, mem_ball_self (by positivity)⟩, N, fun n hn p hp hpi x hx => ?_⟩
    subst hpi
    rw [arakelovSmoothingKernel_apply] at hx
    by_cases hxs : x ∈ (Φ Fr[p]).source
    swap
    · rw [if_neg hxs] at hx; exact absurd rfl hx
    rw [if_pos hxs] at hx
    have hxb : (Φ Fr[p]) x ∈ ball ((Φ Fr[p]) p) (δ[Fr[p]] / ((n : ℝ) + 1)) := by
      by_contra hn'
      apply hx
      unfold arakelovSmoothingProfile
      exact Set.indicator_of_notMem hn' _
    have hsmall : δ[Fr[p]] / ((n : ℝ) + 1) < ε / 2 := by
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hn1]
      have h1 : 2 * δ[Fr[p]] / ε < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      rw [div_lt_iff₀ hε] at h1
      linarith
    have hd : (Φ Fr[p]) x ∈ ball ((Φ Fr[p]) p₀) ε := by
      rw [mem_ball] at hxb ⊢
      have := hp.2
      rw [mem_preimage, mem_ball] at this
      linarith [dist_triangle ((Φ Fr[p]) x) ((Φ Fr[p]) p) ((Φ Fr[p]) p₀)]
    have := hball hd
    rwa [mem_preimage, (Φ Fr[p]).left_inv hxs] at this
  · refine ⟨(tsupport (P.weight i))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds h, 0,
      fun n _ p hp hpi x _ => ?_⟩
    exact absurd (hpi ▸ arakelovSmoothingFrame_mem C σ hSmooth P p) hp

/-- **The supports of `K_n(P, ·)` shrink uniformly** for `P` near any point. -/
theorem arakelovClaim_support_shrink (p₀ : Pt) {U : Set Pt} (hU : U ∈ 𝓝 p₀) :
    ∃ W ∈ 𝓝 p₀, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p ∈ W, ∀ x, Kr n p x ≠ 0 → x ∈ U := by
  choose W hW N hN using arakelovClaim_support_shrink_frame C σ hSmooth P A p₀ hU
  refine ⟨⋂ i, W i, Filter.iInter_mem.mpr hW, Finset.univ.sup N, fun n hn p hp x hx => ?_⟩
  have hNi : N Fr[p] ≤ n := (Finset.le_sup (Finset.mem_univ _)).trans hn
  exact hN Fr[p] n hNi p (mem_iInter.mp hp _) rfl x hx

/-! ### The smoothed Green function -/

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

theorem arakelovClaim_green_integrable (x : Pt) :
    Integrable (fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y) μA := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  exact (arakelovGreenKernel_memLp C σ hSmooth P A hConnected x).integrable one_le_two

theorem arakelovClaim_inner_integrable (n : ℕ) (q x : Pt) :
    Integrable (fun y => (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y) μA :=
  (arakelovClaim_green_integrable C σ hSmooth P A hConnected x).re.mul_bdd
    (arakelovSmoothingKernel_measurable C σ hSmooth P A n q).aestronglyMeasurable
    (Eventually.of_forall (arakelovClaim_kernel_norm_le C σ hSmooth P A n q))

/-- The inner average `I_n(Q, x) = ∫ g(x, y) K_n(Q, y) dμ(y)`. -/
def arakelovClaimInner (n : ℕ) (q x : Pt) : ℝ :=
  ∫ y, (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y ∂μA

theorem arakelovClaim_double_eq (n : ℕ) (p q : Pt) :
    (∫ x, ∫ y, Kr n p x * (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y ∂μA
        ∂μA) = ∫ x, Kr n p x * arakelovClaimInner C σ hSmooth P A hConnected n q x ∂μA := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [arakelovClaimInner, mul_assoc]
  exact integral_const_mul _ _

/-- `I_n(Q, ·)` is integrable: it is a.e. the real part of `𝒢 K_n(Q, ·)`. -/
theorem arakelovClaim_inner_fun_integrable (n : ℕ) (q : Pt) :
    Integrable (arakelovClaimInner C σ hSmooth P A hConnected n q) μA := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hKm : AEStronglyMeasurable (fun y => ((Kr n q y : ℝ) : ℂ)) μA :=
    (Complex.measurable_ofReal.comp
      (arakelovSmoothingKernel_measurable C σ hSmooth P A n q)).aestronglyMeasurable
  have hmem : MemLp (fun y => ((Kr n q y : ℝ) : ℂ)) 2 μA :=
    MemLp.of_bound hKm _ (Eventually.of_forall fun y => by
      rw [Complex.norm_real]; exact arakelovClaim_kernel_norm_le C σ hSmooth P A n q y)
  set F := hmem.toLp
  have hk := arakelovScalarGreenOperator_kernel_L2 C σ hSmooth P A hConnected F
  have hG : Integrable (fun x => RCLike.re (arakelovScalarGreenOperator C σ hSmooth P A F x)) μA :=
    ((Lp.memLp _).integrable one_le_two).re
  refine hG.congr ?_
  filter_upwards [hk] with x hx
  rw [hx]
  have hFe : (fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y * F y) =ᵐ[μA]
      fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y * ((Kr n q y : ℝ) : ℂ) := by
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [hy]
  rw [integral_congr_ae hFe]
  have hint : Integrable (fun y => arakelovGreenKernel C σ hSmooth P A hConnected x y *
      ((Kr n q y : ℝ) : ℂ)) μA :=
    (arakelovClaim_green_integrable C σ hSmooth P A hConnected x).mul_bdd hKm
      (Eventually.of_forall fun y => by
        rw [Complex.norm_real]; exact arakelovClaim_kernel_norm_le C σ hSmooth P A n q y)
  rw [← integral_re hint]
  simp only [arakelovClaimInner]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]

theorem arakelovClaim_outer_integrable (n : ℕ) (p q : Pt) :
    Integrable (fun x => Kr n p x * arakelovClaimInner C σ hSmooth P A hConnected n q x) μA :=
  (arakelovClaim_inner_fun_integrable C σ hSmooth P A hConnected n q).bdd_mul
    (arakelovSmoothingKernel_measurable C σ hSmooth P A n p).aestronglyMeasurable
    (Eventually.of_forall (arakelovClaim_kernel_norm_le C σ hSmooth P A n p))

/-- `g(x, y) = log G(x, y)` off the diagonal. -/
theorem arakelovClaim_green_re (x y : Pt) (hxy : y ≠ x) :
    (arakelovGreenKernel C σ hSmooth P A hConnected x y).re =
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x y) := by
  rw [arakelovGreenKernel_eq_log_of_ne C σ hSmooth P A hConnected x y hxy, Complex.ofReal_re]

/-- A pointwise lower bound off `x` gives a lower bound of `I_n(Q, x)`. -/
theorem arakelovClaim_inner_ge (n : ℕ) (q x : Pt) (f : Pt → ℝ)
    (hf : Integrable (fun y => f y * Kr n q y) μA)
    (hle : ∀ y, y ≠ x → Kr n q y ≠ 0 →
      f y ≤ Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x y)) :
    (∫ y, f y * Kr n q y ∂μA) ≤ arakelovClaimInner C σ hSmooth P A hConnected n q x := by
  refine integral_mono_ae hf (arakelovClaim_inner_integrable C σ hSmooth P A hConnected n q x) ?_
  have hnull := arakelovJR_measure_singleton C σ hSmooth P A x
  refine measure_mono_null (fun y hy => ?_) hnull
  by_contra hyx
  apply hy
  change f y * Kr n q y ≤ (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y
  by_cases hk : Kr n q y = 0
  · simp only [hk, mul_zero, le_refl]
  · rw [arakelovClaim_green_re C σ hSmooth P A hConnected x y hyx]
    exact mul_le_mul_of_nonneg_right (hle y hyx hk)
      (arakelovSmoothingKernel_nonneg C σ hSmooth P A n q y)

theorem arakelovClaim_inner_le (M : ℝ)
    (hM : ∀ p q : Pt, p ≠ q →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤ M)
    (n : ℕ) (q x : Pt) : arakelovClaimInner C σ hSmooth P A hConnected n q x ≤ M := by
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth O P A
  have hK1 := arakelovSmoothingKernel_mass C σ hSmooth P A n q
  have hKi : Integrable (Kr n q) μA := by
    by_contra h; rw [integral_undef h] at hK1; exact zero_ne_one hK1
  calc arakelovClaimInner C σ hSmooth P A hConnected n q x ≤ ∫ y, M * Kr n q y ∂μA := by
        refine integral_mono_ae (arakelovClaim_inner_integrable C σ hSmooth P A hConnected n q x)
          (hKi.const_mul M) ?_
        refine measure_mono_null (fun y hy => ?_) (arakelovJR_measure_singleton C σ hSmooth P A x)
        by_contra hyx
        apply hy
        change (arakelovGreenKernel C σ hSmooth P A hConnected x y).re * Kr n q y ≤ M * Kr n q y
        rw [arakelovClaim_green_re C σ hSmooth P A hConnected x y hyx]
        exact mul_le_mul_of_nonneg_right (hM x y (Ne.symm hyx))
          (arakelovSmoothingKernel_nonneg C σ hSmooth P A n q y)
    _ = M := by rw [integral_const_mul, hK1, mul_one]

theorem arakelovClaim_smoothed_le (M : ℝ)
    (hM : ∀ p q : Pt, p ≠ q →
      Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected p q) ≤ M)
    (n : ℕ) (p q : Pt) :
    (∫ x, Kr n p x * arakelovClaimInner C σ hSmooth P A hConnected n q x ∂μA) ≤ M := by
  have hK1 := arakelovSmoothingKernel_mass C σ hSmooth P A n p
  have hKi : Integrable (Kr n p) μA := by
    by_contra h; rw [integral_undef h] at hK1; exact zero_ne_one hK1
  calc (∫ x, Kr n p x * arakelovClaimInner C σ hSmooth P A hConnected n q x ∂μA)
      ≤ ∫ x, Kr n p x * M ∂μA := by
        refine integral_mono (arakelovClaim_outer_integrable C σ hSmooth P A hConnected n p q)
          (hKi.mul_const M) fun x => ?_
        exact mul_le_mul_of_nonneg_left
          (arakelovClaim_inner_le C σ hSmooth P A hConnected M hM n q x)
          (arakelovSmoothingKernel_nonneg C σ hSmooth P A n p x)
    _ = M := by rw [integral_mul_const, hK1, one_mul]

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
