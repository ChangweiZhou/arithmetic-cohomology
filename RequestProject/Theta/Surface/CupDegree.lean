module

public import RequestProject.Theta.Surface.CupPotential

/-!
# L3′ step 3: the cup integral of two forms with integral periods is a degree

For closed forms `α, β` with potentials modulo `ℤ` (`ModPotential`), `F = (Φ, Ψ) : M → ℝ²/ℤ²`.

* `lin a b`, `lin_det`: the real Jacobian of `F` in a chart has determinant `cw(α, β)`.
* `exists_lift`: local lifts `G : ℂ → ℂ` of `F` on chart discs.
* `exists_regular_value` (**Sard**, chart by chart, with Mathlib's
  `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` and countably many ℤ²-translates).
* `exists_sheet` (inverse function theorem): near a preimage of a regular value, an injective
  sheet with constant orientation sign whose image lies in `ball y (1/2)` and contains a ball.
* `sheet_integral` (change of variables `integral_image_eq_integral_abs_det_fderiv_smul`):
  on a sheet, `∫ a(G) b(G) det DG = ±1` for periodic bumps of mass `1`.
* **`formWedge_eq_int`**: `∫_M α ∧ β ∈ ℤ`, the signed count of the preimages of a regular value
  (step 2 `wedgeW_eq_formWedge` with a bump of mass `1` at the regular value, and partition of
  unity bookkeeping with `setIntegral_density_change`).
-/

@[expose] public noncomputable section

open Set Complex Filter MeasureTheory Metric
open scoped Topology ContDiff
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

universe u

/-! ### Planar part -/

/-- The real-linear map `v ↦ a v + i b v`. -/
def lin (a b : ℂ →L[ℝ] ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (a.prod b)

theorem lin_re (a b : ℂ →L[ℝ] ℝ) (v : ℂ) : (lin a b v).re = a v := by simp [lin]

theorem lin_im (a b : ℂ →L[ℝ] ℝ) (v : ℂ) : (lin a b v).im = b v := by simp [lin]

theorem lin_det (a b : ℂ →L[ℝ] ℝ) : (lin a b).det = cw a b := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, lin_re, lin_im, cw]

/-- `1 − cos 2πt`, a smooth periodic "distance" to `ℤ`. -/
def cdist (t : ℝ) : ℝ := 1 - Real.cos (2 * Real.pi * t)

theorem cdist_nonneg (t : ℝ) : 0 ≤ cdist t := by
  unfold cdist; linarith [Real.cos_le_one (2 * Real.pi * t)]

theorem cdist_eq_zero_iff (t : ℝ) : cdist t = 0 ↔ ∃ n : ℤ, t = n := by
  unfold cdist
  rw [sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * Real.pi) * (t - n) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · linarith [Real.pi_pos]
    · linarith
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩

theorem cdist_periodic : Function.Periodic cdist 1 := fun t => by
  unfold cdist; rw [mul_add, mul_one, Real.cos_add_two_pi]

theorem cdist_contDiff : ContDiff ℝ ∞ cdist :=
  contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem le_cdist {t : ℝ} (ht : |t| ≤ 1 / 2) : 8 * t ^ 2 ≤ cdist t := by
  have hpi := Real.pi_pos
  have h := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi * t) (by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith)
  have h2 : 2 / Real.pi ^ 2 * (2 * Real.pi * t) ^ 2 = 8 * t ^ 2 := by
    field_simp
    ring
  unfold cdist
  linarith

/-- Periodic bumps of mass `1` concentrated near `c + ℤ`. -/
theorem exists_bump (c : ℝ) {κ : ℝ} (hκ : 0 < κ) : ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
    Function.Periodic a 1 ∧ ∫ x in (0 : ℝ)..1, a x = 1 ∧ ∀ t, a t ≠ 0 → cdist (t - c) < κ := by
  set e : ℝ → ℝ := fun t => Real.smoothTransition (1 - cdist (t - c) / κ)
  have he : ContDiff ℝ ∞ e := (Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.sub ((cdist_contDiff.comp (contDiff_id.sub contDiff_const)).div_const κ))
  have hep : Function.Periodic e 1 := fun t => by
    simp only [e]
    rw [show t + 1 - c = (t - c) + 1 by ring, cdist_periodic]
  have hen : ∀ t, 0 ≤ e t := fun t => Real.smoothTransition.nonneg _
  have hec : e c = 1 := by
    simp only [e, sub_self, cdist, mul_zero, Real.cos_zero, zero_div, sub_zero]
    exact Real.smoothTransition.one_of_one_le le_rfl
  have hsupp : ∀ t, e t ≠ 0 → cdist (t - c) < κ := by
    intro t ht
    by_contra h
    push_neg at h
    exact ht (Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, le_div_iff₀ hκ]; linarith))
  set C := ∫ x in (0 : ℝ)..1, e x
  have hC : 0 < C := by
    have h1 : C = ∫ x in (c - 1 / 2)..(c - 1 / 2 + 1), e x := by
      have := hep.intervalIntegral_add_eq 0 (c - 1 / 2)
      rw [zero_add] at this
      exact this
    rw [h1, intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (ae_of_all _ hen)
      (he.continuous.intervalIntegrable _ _)]
    refine ⟨by linarith, ?_⟩
    have hopen : IsOpen (Function.support e ∩ Ioo (c - 1 / 2) (c + 1 / 2)) :=
      he.continuous.isOpen_support.inter isOpen_Ioo
    refine (hopen.measure_pos volume ⟨c, by simp [hec], by constructor <;> linarith⟩).trans_le
      (measure_mono ?_)
    exact inter_subset_inter_right _ fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨fun t => e t / C, he.div_const C, fun t => by simp only [hep t], ?_,
    fun t ht => hsupp t fun h => ht (by simp [h])⟩
  rw [intervalIntegral.integral_div]
  exact div_self hC.ne'

/-- The mass of a periodic bump in a window around its centre. -/
theorem integral_Ioo_bump {a : ℝ → ℝ} (hap : Function.Periodic a 1)
    (ha1 : ∫ x in (0 : ℝ)..1, a x = 1) {c ε : ℝ} (hε : ε ≤ 1 / 2)
    (has : ∀ t, |t| ≤ 1 / 2 → a (c + t) ≠ 0 → |t| < ε / 2) :
    ∫ x in Ioo (c - ε / 2) (c + ε / 2), a x = 1 := by
  have h1 : ∫ x in (c - 1 / 2)..(c - 1 / 2 + 1), a x = 1 := by
    rw [hap.intervalIntegral_add_eq (c - 1 / 2) 0, zero_add, ha1]
  rw [intervalIntegral.integral_of_le (by linarith),
    show c - 1 / 2 + 1 = c + 1 / 2 by ring] at h1
  rw [← h1]
  refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioc
    (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) fun x hx => ?_).symm
  by_contra hne
  have habs : |x - c| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have := has (x - c) habs (by rwa [add_sub_cancel])
  exact hx.2 ⟨by linarith [(abs_lt.1 this).1], by linarith [(abs_lt.1 this).2]⟩

/-- `∫_V a(Re v) b(Im v) = 1` on a set `V` with `ball y ε ⊆ V ⊆ ball y (1/2)`. -/
theorem integral_bump_prod {V : Set ℂ} (hVm : MeasurableSet V) {y : ℂ} {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsub : V ⊆ ball y (1 / 2)) (hball : ball y ε ⊆ V) {a b : ℝ → ℝ}
    (hap : Function.Periodic a 1) (ha1 : ∫ x in (0 : ℝ)..1, a x = 1)
    (has : ∀ t, |t| ≤ 1 / 2 → a (y.re + t) ≠ 0 → |t| < ε / 2)
    (hbp : Function.Periodic b 1) (hb1 : ∫ x in (0 : ℝ)..1, b x = 1)
    (hbs : ∀ t, |t| ≤ 1 / 2 → b (y.im + t) ≠ 0 → |t| < ε / 2) :
    ∫ v in V, a v.re * b v.im = 1 := by
  set A := Ioo (y.re - ε / 2) (y.re + ε / 2)
  set B := Ioo (y.im - ε / 2) (y.im + ε / 2)
  set a' := A.indicator a
  set b' := B.indicator b
  have hk : ∀ v ∈ V, a v.re * b v.im = a' v.re * b' v.im := by
    intro v hv
    simp only [a', b']
    have hd : ‖v - y‖ < 1 / 2 := by
      have := hsub hv; rwa [mem_ball, dist_eq_norm] at this
    have hre : |v.re - y.re| ≤ 1 / 2 := by
      have := abs_re_le_norm (v - y); rw [sub_re] at this; linarith
    have him : |v.im - y.im| ≤ 1 / 2 := by
      have := abs_im_le_norm (v - y); rw [sub_im] at this; linarith
    by_cases ha0 : a v.re = 0
    · rw [ha0, zero_mul, indicator_apply_eq_zero.2 fun _ => ha0, zero_mul]
    by_cases hb0 : b v.im = 0
    · rw [hb0, mul_zero, indicator_apply_eq_zero.2 fun _ => hb0, mul_zero]
    have h1 := has (v.re - y.re) hre (by rwa [add_sub_cancel])
    have h2 := hbs (v.im - y.im) him (by rwa [add_sub_cancel])
    rw [indicator_of_mem (show v.re ∈ A from ⟨by linarith [(abs_lt.1 h1).1],
      by linarith [(abs_lt.1 h1).2]⟩), indicator_of_mem (show v.im ∈ B from
      ⟨by linarith [(abs_lt.1 h2).1], by linarith [(abs_lt.1 h2).2]⟩)]
  rw [setIntegral_congr_fun hVm hk,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_]
  · have h := volume_preserving_equiv_real_prod.integral_comp'
      (fun p : ℝ × ℝ => a' p.1 * b' p.2)
    simp only [measurableEquivRealProd_apply] at h
    rw [h, Measure.volume_eq_prod, integral_prod_mul, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioo, integral_Ioo_bump hap ha1 hε has,
      integral_Ioo_bump hbp hb1 hε hbs, mul_one]
  · by_contra hne
    have hre : v.re ∈ A := mem_of_indicator_ne_zero (left_ne_zero_of_mul hne)
    have him : v.im ∈ B := mem_of_indicator_ne_zero (right_ne_zero_of_mul hne)
    apply hv (hball _)
    rw [mem_ball, dist_eq_norm]
    have h1 : |v.re - y.re| < ε / 2 := abs_lt.2 ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have h2 : |v.im - y.im| < ε / 2 := abs_lt.2 ⟨by linarith [him.1], by linarith [him.2]⟩
    have := norm_le_abs_re_add_abs_im (v - y)
    rw [sub_re, sub_im] at this
    linarith

/-- **The sheet integral**: on an injective sheet with constant orientation sign `s`,
`∫ a(G) b(G) det DG = s`. -/
theorem sheet_integral {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ} {L : ℂ → (ℂ →L[ℝ] ℂ)}
    (hG : ∀ w ∈ U, HasFDerivAt G (L w) w) (hinj : InjOn G U) {s : ℝ} {c : ℂ → ℝ}
    (hc : ∀ w ∈ U, c w = s * |(L w).det|) (hGU : IsOpen (G '' U)) {y : ℂ} {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hsub : G '' U ⊆ ball y (1 / 2)) (hball : ball y ε ⊆ G '' U) {a b : ℝ → ℝ}
    (hap : Function.Periodic a 1) (ha1 : ∫ x in (0 : ℝ)..1, a x = 1)
    (has : ∀ t, |t| ≤ 1 / 2 → a (y.re + t) ≠ 0 → |t| < ε / 2)
    (hbp : Function.Periodic b 1) (hb1 : ∫ x in (0 : ℝ)..1, b x = 1)
    (hbs : ∀ t, |t| ≤ 1 / 2 → b (y.im + t) ≠ 0 → |t| < ε / 2) :
    ∫ w in U, a (G w).re * b (G w).im * c w = s := by
  have hmeas : MeasurableSet (G '' U) := hGU.measurableSet
  calc ∫ w in U, a (G w).re * b (G w).im * c w
      = ∫ w in U, s * (|(L w).det| • (a (G w).re * b (G w).im)) :=
        setIntegral_congr_fun hU.measurableSet fun w hw => by
          rw [hc w hw, smul_eq_mul]; ring
    _ = s * ∫ v in G '' U, a v.re * b v.im := by
        rw [integral_const_mul, integral_image_eq_integral_abs_det_fderiv_smul volume
          hU.measurableSet (fun w hw => (hG w hw).hasFDerivWithinAt) hinj]
    _ = s := by
        rw [integral_bump_prod hmeas hε hsub hball hap ha1 has hbp hb1 hbs, mul_one]

/-! ### Lifts, Sard, sheets -/

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}

/-- `(Φ, Ψ)(p) ≡ y` modulo `ℤ²`. -/
def LatEq (Φ Ψ : M → ℝ) (y : ℂ) (p : M) : Prop :=
  ∃ m n : ℤ, Φ p = y.re + m ∧ Ψ p = y.im + n

theorem int_eq_zero_of_abs_lt {m : ℤ} (h : |(m : ℝ)| < 1 / 2) : m = 0 := by
  by_contra hm
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  linarith

variable {α β : SmoothRealForm S}

/-- Local lifts of `(Φ, Ψ)` on chart discs. -/
theorem exists_lift (Φ : ModPotential α) (Ψ : ModPotential β) {i : S.ι} {z : ℂ}
    (hz : z ∈ (S.chart i).target) :
    ∃ r > 0, ∃ G : ℂ → ℂ, ball z r ⊆ (S.chart i).target ∧ ContDiffOn ℝ ∞ G (ball z r) ∧
      (∀ w ∈ ball z r, HasFDerivAt G (lin (α.coeff i w) (β.coeff i w)) w) ∧
      ∀ w ∈ ball z r, ∃ m n : ℤ, Φ.Φ ((S.chart i).symm w) = (G w).re + m ∧
        Ψ.Φ ((S.chart i).symm w) = (G w).im + n := by
  obtain ⟨r₁, hr₁, g₁, hb₁, hg₁, hn₁⟩ := Φ.loc i z hz
  obtain ⟨r₂, hr₂, g₂, hb₂, hg₂, hn₂⟩ := Ψ.loc i z hz
  have h1 : ball z (min r₁ r₂) ⊆ ball z r₁ := ball_subset_ball (min_le_left _ _)
  have h2 : ball z (min r₁ r₂) ⊆ ball z r₂ := ball_subset_ball (min_le_right _ _)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w => Complex.equivRealProdCLM.symm (g₁ w, g₂ w),
    h1.trans hb₁, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
      (((ModPotential.lift_contDiffOn hb₁ hg₁).mono h1).prodMk
        ((ModPotential.lift_contDiffOn hb₂ hg₂).mono h2))
  · exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
      ((hg₁ w (h1 hw)).prodMk (hg₂ w (h2 hw)))
  · obtain ⟨m, hm⟩ := hn₁ w (h1 hw)
    obtain ⟨n, hn⟩ := hn₂ w (h2 hw)
    exact ⟨m, n, by simpa using hm, by simpa using hn⟩

/-- **Sard**: a regular value of `(Φ, Ψ) mod ℤ²` exists. -/
theorem exists_regular_value [CompactSpace M] (Φ : ModPotential α) (Ψ : ModPotential β) :
    ∃ y : ℂ, ∀ p, LatEq Φ.Φ Ψ.Φ y p → ∃ i, p ∈ (S.chart i).source ∧
      cw (α.coeff i (S.chart i p)) (β.coeff i (S.chart i p)) ≠ 0 := by
  have hdata : ∀ p : M, ∃ i : S.ι, ∃ r > 0, ∃ G : ℂ → ℂ, p ∈ (S.chart i).source ∧
      (∀ w ∈ ball (S.chart i p) r, HasFDerivAt G (lin (α.coeff i w) (β.coeff i w)) w) ∧
      ∀ w ∈ ball (S.chart i p) r, ∃ m n : ℤ, Φ.Φ ((S.chart i).symm w) = (G w).re + m ∧
        Ψ.Φ ((S.chart i).symm w) = (G w).im + n := by
    intro p
    obtain ⟨i, hp⟩ := S.cover p
    obtain ⟨r, hr, G, -, -, hG, hn⟩ := exists_lift Φ Ψ ((S.chart i).map_source hp)
    exact ⟨i, r, hr, G, hp, hG, hn⟩
  choose ι r hr G hp hG hn using hdata
  set O : M → Set M := fun p =>
    (S.chart (ι p)).source ∩ (S.chart (ι p)) ⁻¹' ball (S.chart (ι p) p) (r p)
  have hOo : ∀ p, IsOpen (O p) := fun p =>
    (S.chart (ι p)).continuousOn.isOpen_inter_preimage (S.chart (ι p)).open_source isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hOo
    (fun p _ => mem_iUnion.2 ⟨p, hp p, mem_ball_self (hr p)⟩)
  set Cr : M → Set ℂ := fun p =>
    {w | w ∈ ball (S.chart (ι p) p) (r p) ∧ cw (α.coeff (ι p) w) (β.coeff (ι p) w) = 0}
  have hN : ∀ p, volume (G p '' Cr p) = 0 := fun p =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun w hw => (hG p w hw.1).hasFDerivWithinAt) (fun w hw => by rw [lin_det]; exact hw.2)
  set Bad : Set ℂ := ⋃ p ∈ (t : Set M), ⋃ m : ℤ, ⋃ n : ℤ,
    (fun y => y + ((m : ℂ) + (n : ℂ) * I)) ⁻¹' (G p '' Cr p)
  have hBad : volume Bad = 0 := by
    refine (measure_biUnion_null_iff t.countable_toSet).2 fun p _ => ?_
    refine measure_iUnion_null fun m => measure_iUnion_null fun n => ?_
    rw [measure_preimage_add_right]
    exact hN p
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Bad := by
    by_contra h
    push_neg at h
    have : volume (univ : Set ℂ) = 0 := measure_mono_null (fun y _ => h y) hBad
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' this
  refine ⟨y, fun p hpy => ?_⟩
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (ht (mem_univ p))
  refine ⟨ι q, hpq.1, fun h0 => hy ?_⟩
  obtain ⟨m, n, hm, hn'⟩ := hpy
  obtain ⟨m', n', hm', hn''⟩ := hn q _ hpq.2
  rw [(S.chart (ι q)).left_inv hpq.1] at hm' hn''
  refine mem_iUnion₂.2 ⟨q, hqt, mem_iUnion.2 ⟨m - m', mem_iUnion.2 ⟨n - n',
    ⟨S.chart (ι q) p, ⟨hpq.2, h0⟩, ?_⟩⟩⟩⟩
  apply Complex.ext <;> simp <;> linarith

/-- **A sheet** around a preimage `p` of a regular value (inverse function theorem). -/
theorem exists_sheet (Φ : ModPotential α) (Ψ : ModPotential β) {y : ℂ} {i : S.ι} {p : M}
    (hp : p ∈ (S.chart i).source) (hy : LatEq Φ.Φ Ψ.Φ y p)
    (hreg : cw (α.coeff i (S.chart i p)) (β.coeff i (S.chart i p)) ≠ 0) {O : Set ℂ}
    (hO : IsOpen O) (hpO : S.chart i p ∈ O) :
    ∃ (U : Set ℂ) (G : ℂ → ℂ) (s : ℤ) (ε : ℝ) (C : Set ℂ), IsOpen U ∧ S.chart i p ∈ U ∧ U ⊆ O ∧
      IsCompact C ∧ U ⊆ C ∧ C ⊆ (S.chart i).target ∧ (s = 1 ∨ s = -1) ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      (∀ w ∈ U, HasFDerivAt G (lin (α.coeff i w) (β.coeff i w)) w) ∧ InjOn G U ∧
      (∀ w ∈ U, cw (α.coeff i w) (β.coeff i w) =
        (s : ℝ) * |(lin (α.coeff i w) (β.coeff i w)).det|) ∧
      (∀ w ∈ U, ∃ m n : ℤ, Φ.Φ ((S.chart i).symm w) = (G w).re + m ∧
        Ψ.Φ ((S.chart i).symm w) = (G w).im + n) ∧
      IsOpen (G '' U) ∧ G '' U ⊆ ball y (1 / 2) ∧ ball y ε ⊆ G '' U ∧
      (∀ q ∈ (S.chart i).source, S.chart i q ∈ U → LatEq Φ.Φ Ψ.Φ y q → q = p) := by
  set z := S.chart i p
  have hz : z ∈ (S.chart i).target := (S.chart i).map_source hp
  obtain ⟨r, hr, G₀, hb, hGs, hG, hn⟩ := exists_lift Φ Ψ hz
  obtain ⟨m, n, hm, hn₁⟩ := hy
  obtain ⟨m', n', hm', hn'⟩ := hn z (mem_ball_self hr)
  rw [(S.chart i).left_inv hp] at hm' hn'
  set c : ℂ := ((m' - m : ℤ) : ℂ) + ((n' - n : ℤ) : ℂ) * I
  set G : ℂ → ℂ := fun w => G₀ w + c
  have hGz : G z = y := by
    apply Complex.ext <;> simp [G, c] <;> linarith
  have hGd : ∀ w ∈ ball z r, HasFDerivAt G (lin (α.coeff i w) (β.coeff i w)) w :=
    fun w hw => (hG w hw).add_const c
  have hGsm : ContDiffOn ℝ ∞ G (ball z r) := hGs.add contDiffOn_const
  have hstrict : HasStrictFDerivAt G (lin (α.coeff i z) (β.coeff i z)) z := by
    have := (hGsm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).hasStrictFDerivAt
      (by simp)
    rwa [(hGd z (mem_ball_self hr)).fderiv] at this
  have hdet : (lin (α.coeff i z) (β.coeff i z)).det ≠ 0 := by rw [lin_det]; exact hreg
  have hstrict' : HasStrictFDerivAt G
      (((lin (α.coeff i z) (β.coeff i z)).toContinuousLinearEquivOfDetNeZero hdet :
        ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hstrict
  set e := hstrict'.toOpenPartialHomeomorph G
  set s : ℤ := if 0 < cw (α.coeff i z) (β.coeff i z) then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    by_cases h : 0 < cw (α.coeff i z) (β.coeff i z) <;> simp [s, h]
  have hsz : 0 < (s : ℝ) * cw (α.coeff i z) (β.coeff i z) := by
    by_cases h : 0 < cw (α.coeff i z) (β.coeff i z)
    · simp [s, h]
    · simp only [s, if_neg h]
      have := lt_of_le_of_ne (not_lt.1 h) hreg
      push_cast
      linarith
  have hcwc : ContinuousOn (fun w => (s : ℝ) * cw (α.coeff i w) (β.coeff i w)) (ball z r) :=
    continuousOn_const.mul (continuousOn_cw ((α.smooth i).continuousOn.mono hb)
      ((β.smooth i).continuousOn.mono hb))
  set U := ((e.source ∩ O) ∩ (ball z r ∩ (fun w => (s : ℝ) * cw (α.coeff i w) (β.coeff i w)) ⁻¹'
    Ioi 0)) ∩ (ball z (r / 2) ∩ G ⁻¹' ball y (1 / 2))
  have hr2 : ball z (r / 2) ⊆ ball z r := ball_subset_ball (by linarith)
  have hUo : IsOpen U := ((e.open_source.inter hO).inter
    (hcwc.isOpen_inter_preimage isOpen_ball isOpen_Ioi)).inter
    ((hGsm.continuousOn.mono hr2).isOpen_inter_preimage isOpen_ball isOpen_ball)
  have hzU : z ∈ U := ⟨⟨⟨hstrict'.mem_toOpenPartialHomeomorph_source, hpO⟩,
    mem_ball_self hr, hsz⟩, mem_ball_self (by linarith), by
      change G z ∈ ball y (1 / 2); rw [hGz]; exact mem_ball_self (by norm_num)⟩
  have hUb : U ⊆ ball z r := fun w hw => hw.1.2.1
  have hUe : U ⊆ e.source := fun w hw => hw.1.1.1
  have himg : IsOpen (G '' U) := e.isOpen_image_of_subset_source hUo hUe
  have hinj : InjOn G U := e.injOn.mono hUe
  have hlift : ∀ w ∈ U, ∃ m n : ℤ, Φ.Φ ((S.chart i).symm w) = (G w).re + m ∧
      Ψ.Φ ((S.chart i).symm w) = (G w).im + n := by
    intro w hw
    obtain ⟨m'', n'', h1, h2⟩ := hn w (hUb hw)
    refine ⟨m'' - m' + m, n'' - n' + n, ?_, ?_⟩
    · simp only [G, c, add_re, intCast_re, mul_re, intCast_im, I_re, I_im]
      push_cast
      linarith
    · simp only [G, c, add_im, intCast_im, mul_im, intCast_re, I_re, I_im]
      push_cast
      linarith
  have hsub : G '' U ⊆ ball y (1 / 2) := by
    rintro _ ⟨w, hw, rfl⟩; exact hw.2.2
  obtain ⟨ε, hε, hεb⟩ := Metric.isOpen_iff.1 himg y ⟨z, hzU, hGz⟩
  refine ⟨U, G, s, min ε (1 / 2), closedBall z (r / 2), hUo, hzU, fun w hw => hw.1.1.2,
    isCompact_closedBall _ _, fun w hw => ball_subset_closedBall hw.2.1,
    (closedBall_subset_ball (by linarith)).trans hb, hs,
    lt_min hε (by norm_num), min_le_right _ _, fun w hw => hGd w (hUb hw), hinj,
    fun w hw => ?_, hlift, himg, hsub, (ball_subset_ball (min_le_left _ _)).trans hεb, ?_⟩
  · rw [lin_det]
    have h := hw.1.2.2
    simp only [mem_preimage, mem_Ioi] at h
    rcases hs with h1 | h1 <;> rw [h1] at h ⊢ <;> push_cast at h ⊢
    · rw [abs_of_pos (by linarith)]; ring
    · rw [abs_of_neg (by linarith)]; ring
  · intro q hq hqU hqy
    obtain ⟨m₁, n₁, h1, h2⟩ := hqy
    obtain ⟨m₂, n₂, h3, h4⟩ := hlift _ hqU
    rw [(S.chart i).left_inv hq] at h3 h4
    have hb' := hsub ⟨_, hqU, rfl⟩
    rw [mem_ball, dist_eq_norm] at hb'
    have hre : m₁ - m₂ = 0 := by
      refine int_eq_zero_of_abs_lt ?_
      have := abs_re_le_norm (G (S.chart i q) - y)
      rw [sub_re] at this
      push_cast
      rw [show (m₁ : ℝ) - m₂ = (G (S.chart i q)).re - y.re by linarith]
      linarith
    have him : n₁ - n₂ = 0 := by
      refine int_eq_zero_of_abs_lt ?_
      have := abs_im_le_norm (G (S.chart i q) - y)
      rw [sub_im] at this
      push_cast
      rw [show (n₁ : ℝ) - n₂ = (G (S.chart i q)).im - y.im by linarith]
      linarith
    have hGq : G (S.chart i q) = G z := by
      rw [hGz]
      have e1 : (m₁ : ℝ) = m₂ := by exact_mod_cast sub_eq_zero.1 hre
      have e2 : (n₁ : ℝ) = n₂ := by exact_mod_cast sub_eq_zero.1 him
      apply Complex.ext <;> linarith
    have := hinj hqU hzU hGq
    rw [← (S.chart i).left_inv hq, this, (S.chart i).left_inv hp]

/-! ### Partition-of-unity bookkeeping -/

theorem exists_pos_le_finset {ι : Type*} (T : Finset ι) (f : ι → ℝ) (hf : ∀ p ∈ T, 0 < f p) :
    ∃ c > 0, ∀ p ∈ T, c ≤ f p := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨c, hc, hle⟩ := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    refine ⟨min c (f a), lt_min hc (hf a (Finset.mem_insert_self a T)), fun p hp => ?_⟩
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle p hp)

/-- Integrability of a localised density in the chart of its partition function. -/
theorem integrableOn_loc_own [CompactSpace M] (P : ChartPartition S) (i : S.ι) {H : ℂ → ℝ}
    (hH : ContinuousOn H (S.chart i).target) {V : Set M} (hV : IsOpen V) :
    IntegrableOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z) *
      (V.indicator 1 ((S.chart i).symm z) * H z)) (S.chart i).target := by
  have hρc : ContinuousOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z))
      (S.chart i).target :=
    (P.toPartitionOfUnity i).continuous.comp_continuousOn (S.chart i).continuousOn_symm
  have hg : IntegrableOn (fun z => P.toPartitionOfUnity i ((S.chart i).symm z) * H z)
      (S.chart i).target :=
    integrableOn_target_of_vanish i (hρc.mul hH) (isClosed_tsupport _).isCompact
      (P.subordinate i) fun z _ hz => by rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hE : IsOpen ((S.chart i).target ∩ (S.chart i).symm ⁻¹' V) :=
    (S.chart i).continuousOn_symm.isOpen_inter_preimage (S.chart i).open_target hV
  refine (hg.indicator hE.measurableSet).congr_fun (fun z hz => ?_)
    (S.chart i).open_target.measurableSet
  by_cases h : (S.chart i).symm z ∈ V
  · rw [indicator_of_mem (show z ∈ (S.chart i).target ∩ (S.chart i).symm ⁻¹' V from ⟨hz, h⟩),
      indicator_of_mem h]
    simp
  · rw [indicator_of_notMem (fun h' => h h'.2), indicator_of_notMem h]
    simp

/-- **Localisation**: the partition sum of a density cut down to a set `V` lying in one chart
`j` (with compact closure there) is the chart integral over `chart j '' V`. -/
theorem sum_integral_loc [CompactSpace M] (P : ChartPartition S) {H : S.ι → ℂ → ℝ}
    (hHc : ∀ k, ContinuousOn (H k) (S.chart k).target)
    (hcoc : ∀ i j z, z ∈ (transition S.chart i j).source →
      H i z = normSq (deriv (transition S.chart i j) z) * H j (transition S.chart i j z))
    {j : S.ι} {U C : Set ℂ} (hU : IsOpen U) (hC : IsCompact C) (hUC : U ⊆ C)
    (hCt : C ⊆ (S.chart j).target) :
    ∑ i ∈ @Finset.univ _ S.fintype, ∫ z in (S.chart i).target,
      P.toPartitionOfUnity i ((S.chart i).symm z) *
        (((S.chart j).source ∩ S.chart j ⁻¹' U).indicator 1 ((S.chart i).symm z) * H i z) =
      ∫ w in U, H j w := by
  letI := S.fintype
  set V := (S.chart j).source ∩ S.chart j ⁻¹' U
  have hmemV : ∀ w ∈ (S.chart j).target, (S.chart j).symm w ∈ V ↔ w ∈ U := fun w hw =>
    ⟨fun h => by have := h.2; rwa [mem_preimage, (S.chart j).right_inv hw] at this,
      fun h => ⟨(S.chart j).map_target hw, by rwa [mem_preimage, (S.chart j).right_inv hw]⟩⟩
  -- move each term to chart `j`
  have hchange : ∀ i, ∫ z in (S.chart i).target, P.toPartitionOfUnity i ((S.chart i).symm z) *
      (V.indicator 1 ((S.chart i).symm z) * H i z) =
      ∫ w in (S.chart j).target, P.toPartitionOfUnity i ((S.chart j).symm w) *
      (V.indicator 1 ((S.chart j).symm w) * H j w) := by
    intro i
    refine setIntegral_density_change (fun k z => P.toPartitionOfUnity i ((S.chart k).symm z) *
      (V.indicator 1 ((S.chart k).symm z) * H k z)) i j (fun z hz => ?_)
      (fun z _ hz => ?_) (fun w _ hw => ?_)
    · have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
        (S.chart j).left_inv hz.2
      simp only [hp]
      rw [hcoc i j z hz]
      ring
    · simp only
      rw [indicator_of_notMem (fun h => hz h.1)]
      simp
    · simp only
      rw [image_eq_zero_of_notMem_tsupport fun h => hw (P.subordinate i h), zero_mul]
  -- integrability in chart `j`
  have hint : ∀ i, IntegrableOn (fun w => P.toPartitionOfUnity i ((S.chart j).symm w) *
      (V.indicator 1 ((S.chart j).symm w) * H j w)) (S.chart j).target := by
    intro i
    have hcont : ContinuousOn (fun w => P.toPartitionOfUnity i ((S.chart j).symm w) * H j w)
        C := (((P.toPartitionOfUnity i).continuous.comp_continuousOn
          (S.chart j).continuousOn_symm).mul (hHc j)).mono hCt
    have h1 := (hcont.integrableOn_compact (μ := volume) hC).mono_set hUC
    have h2 : IntegrableOn (fun w => P.toPartitionOfUnity i ((S.chart j).symm w) *
        (V.indicator 1 ((S.chart j).symm w) * H j w)) U :=
      h1.congr_fun (fun w hw => by
        rw [indicator_of_mem ((hmemV w (hCt (hUC hw))).2 hw)]; simp) hU.measurableSet
    refine h2.of_forall_diff_eq_zero (S.chart j).open_target.measurableSet fun w hw => ?_
    rw [indicator_of_notMem (fun h => hw.2 ((hmemV w hw.1).1 h))]
    simp
  rw [Finset.sum_congr rfl fun i _ => hchange i,
    ← integral_finset_sum _ fun i _ => hint i]
  have hsum : ∀ w ∈ (S.chart j).target, ∑ i, P.toPartitionOfUnity i ((S.chart j).symm w) *
      (V.indicator 1 ((S.chart j).symm w) * H j w) = U.indicator (H j) w := by
    intro w hw
    rw [← Finset.sum_mul]
    have h1 : ∑ i, P.toPartitionOfUnity i ((S.chart j).symm w) = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact P.toPartitionOfUnity.sum_eq_one (mem_univ _)
    rw [h1, one_mul]
    by_cases h : w ∈ U
    · rw [indicator_of_mem ((hmemV w hw).2 h), indicator_of_mem h]; simp
    · rw [indicator_of_notMem (fun h' => h ((hmemV w hw).1 h')), indicator_of_notMem h]; simp
  rw [setIntegral_congr_fun (S.chart j).open_target.measurableSet hsum,
    setIntegral_indicator hU.measurableSet, inter_eq_right.2 (hUC.trans hCt)]

/-! ### The degree -/

theorem mem_compl_biUnion_iff {T : Finset M} {V : M → Set M} {q : M} :
    q ∈ (⋃ p ∈ (T : Set M), V p)ᶜ ↔ ∀ p ∈ T, q ∉ V p := by
  simp

/-- **Step 3**: the cup integral of two closed forms with potentials modulo `ℤ` is an integer
(the signed number of preimages of a regular value). -/
theorem formWedge_eq_int [CompactSpace M] [T2Space M] (P : SmoothChartPartition S)
    (hα : α.IsClosedForm) (hβ : β.IsClosedForm) (Φ : ModPotential α) (Ψ : ModPotential β) :
    ∃ N : ℤ, formWedge S P.toChartPartition α β = N := by
  classical
  letI := S.fintype
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · refine ⟨0, ?_⟩
    unfold formWedge
    push_cast
    refine Finset.sum_eq_zero fun i _ => ?_
    have : (S.chart i).target = ∅ :=
      eq_empty_of_forall_notMem fun z _ => IsEmpty.false ((S.chart i).symm z)
    rw [this, Measure.restrict_empty, integral_zero_measure]
  haveI : Nonempty S.ι := ⟨(S.cover p₀).choose⟩
  obtain ⟨y, hreg⟩ := exists_regular_value Φ Ψ
  choose! ι hι using hreg
  set K := {p | LatEq Φ.Φ Ψ.Φ y p}
  -- the distance function to the fibre
  set D : M → ℝ := fun p => cdist (Φ.Φ p - y.re) + cdist (Ψ.Φ p - y.im)
  have hcd : ∀ c : ℝ, Function.Periodic (fun t => cdist (t - c)) 1 := fun c t => by
    simp only
    rw [show t + 1 - c = t - c + 1 by ring, cdist_periodic]
  have hcds : ∀ c : ℝ, ContDiff ℝ ∞ (fun t => cdist (t - c)) := fun c =>
    cdist_contDiff.comp (contDiff_id.sub contDiff_const)
  have hDc : Continuous D :=
    (Φ.continuous_comp (hcd y.re) (hcds y.re)).add (Ψ.continuous_comp (hcd y.im) (hcds y.im))
  have hDn : ∀ p, 0 ≤ D p := fun p => add_nonneg (cdist_nonneg _) (cdist_nonneg _)
  have hD0 : ∀ p, D p = 0 → p ∈ K := by
    intro p hp
    have h1 := cdist_nonneg (Φ.Φ p - y.re)
    have h2 := cdist_nonneg (Ψ.Φ p - y.im)
    simp only [D] at hp
    obtain ⟨m, hm⟩ := (cdist_eq_zero_iff _).1 (show cdist (Φ.Φ p - y.re) = 0 by linarith)
    obtain ⟨n, hn⟩ := (cdist_eq_zero_iff _).1 (show cdist (Ψ.Φ p - y.im) = 0 by linarith)
    exact ⟨m, n, by linarith, by linarith⟩
  have hKD : ∀ p ∈ K, D p = 0 := by
    rintro p ⟨m, n, hm, hn⟩
    simp only [D]
    rw [(cdist_eq_zero_iff _).2 ⟨m, by linarith⟩, (cdist_eq_zero_iff _).2 ⟨n, by linarith⟩,
      add_zero]
  have hKc : IsCompact K := by
    have : K = D ⁻¹' {0} := Set.ext fun p => ⟨fun h => hKD p h, fun h => hD0 p h⟩
    rw [this]
    exact (isClosed_singleton.preimage hDc).isCompact
  -- stage 1: finiteness of the fibre
  have h1 : ∀ p ∈ K, ∃ U : Set ℂ, IsOpen U ∧ S.chart (ι p) p ∈ U ∧
      ∀ q ∈ (S.chart (ι p)).source, S.chart (ι p) q ∈ U → LatEq Φ.Φ Ψ.Φ y q → q = p := by
    intro p hp
    obtain ⟨U, -, -, -, -, hUo, hpU, -, -, -, -, -, -, -, -, -, -, -, -, -, -, huniq⟩ :=
      exists_sheet Φ Ψ (hι p hp).1 hp (hι p hp).2 isOpen_univ (mem_univ _)
    exact ⟨U, hUo, hpU, huniq⟩
  choose! U₀ hU₀o hU₀p hU₀u using h1
  set V₀ : K → Set M := fun p => (S.chart (ι p)).source ∩ S.chart (ι p) ⁻¹' U₀ p
  have hV₀o : ∀ p, IsOpen (V₀ p) := fun p =>
    (S.chart (ι p)).continuousOn.isOpen_inter_preimage (S.chart (ι p)).open_source (hU₀o p p.2)
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover V₀ hV₀o fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, (hι p hp).1, hU₀p p hp⟩
  set T : Finset M := t.image Subtype.val
  have hTK : ∀ p ∈ T, p ∈ K := fun p hp => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hp
    exact q.2
  have hKT : ∀ q ∈ K, q ∈ T := by
    intro q hq
    obtain ⟨p, hpt, hqp⟩ := mem_iUnion₂.1 (ht hq)
    have := hU₀u p p.2 q hqp.1 hqp.2 hq
    rw [this]
    exact Finset.mem_image_of_mem _ hpt
  -- stage 2: disjoint sheets
  obtain ⟨W, hWo, hWd⟩ := (T : Set M).toFinite.t2_separation
  have hOo : ∀ p, IsOpen ((S.chart (ι p)).target ∩ (S.chart (ι p)).symm ⁻¹' W p) := fun p =>
    (S.chart (ι p)).continuousOn_symm.isOpen_inter_preimage (S.chart (ι p)).open_target
      (hWo p).2
  have hpO : ∀ p ∈ K, S.chart (ι p) p ∈
      (S.chart (ι p)).target ∩ (S.chart (ι p)).symm ⁻¹' W p := fun p hp =>
    ⟨(S.chart (ι p)).map_source (hι p hp).1, by
      rw [mem_preimage, (S.chart (ι p)).left_inv (hι p hp).1]; exact (hWo p).1⟩
  have h2 := fun p (hp : p ∈ K) => exists_sheet Φ Ψ (hι p hp).1 hp (hι p hp).2 (hOo p) (hpO p hp)
  choose! U G s ε C hUo hpU hUO hCc hUC hCt hs hε hε2 hGd hinj hsign hlift hGUo hsub hball
    huniq using h2
  set V : M → Set M := fun p => (S.chart (ι p)).source ∩ S.chart (ι p) ⁻¹' U p
  have hVo : ∀ p ∈ K, IsOpen (V p) := fun p hp =>
    (S.chart (ι p)).continuousOn.isOpen_inter_preimage (S.chart (ι p)).open_source (hUo p hp)
  have hpV : ∀ p ∈ K, p ∈ V p := fun p hp => ⟨(hι p hp).1, hpU p hp⟩
  have hVW : ∀ p ∈ K, V p ⊆ W p := by
    intro p hp q hq
    have := (hUO p hp hq.2).2
    rwa [mem_preimage, (S.chart (ι p)).left_inv hq.1] at this
  have hdisj : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → Disjoint (V p) (V p') := fun p hp p' hp' hne =>
    (hWd (Finset.mem_coe.2 hp) (Finset.mem_coe.2 hp') hne).mono (hVW p (hTK p hp))
      (hVW p' (hTK p' hp'))
  -- stage 3: a positive lower bound for `D` off the sheets
  set R := (⋃ p ∈ (T : Set M), V p)ᶜ
  have hRc : IsCompact R := by
    refine (isClosed_compl_iff.2 ?_).isCompact
    exact isOpen_biUnion fun p hp => hVo p (hTK p hp)
  obtain ⟨δ₀, hδ₀, hδ⟩ : ∃ δ₀ > 0, ∀ q, (∀ p ∈ T, q ∉ V p) → δ₀ ≤ D q := by
    rcases R.eq_empty_or_nonempty with hRe | hRne
    · refine ⟨1, one_pos, fun q hq => ?_⟩
      have : q ∈ R := mem_compl_biUnion_iff.2 hq
      rw [hRe] at this
      exact absurd this (notMem_empty q)
    · obtain ⟨q₀, hq₀, hmin⟩ := hRc.exists_isMinOn hRne hDc.continuousOn
      refine ⟨D q₀, lt_of_le_of_ne (hDn q₀) fun h0 => ?_, fun q hq =>
        hmin (mem_compl_biUnion_iff.2 hq)⟩
      have hq₀K := hD0 q₀ h0.symm
      exact mem_compl_biUnion_iff.1 hq₀ q₀ (hKT q₀ hq₀K) (hpV q₀ hq₀K)
  obtain ⟨ε₀, hε₀, hε₀le⟩ := exists_pos_le_finset T ε fun p hp => hε p (hTK p hp)
  -- the bumps
  set κ := min (δ₀ / 2) (2 * ε₀ ^ 2)
  have hκ : 0 < κ := lt_min (by linarith) (by positivity)
  obtain ⟨a, ha, hap, ha1, has⟩ := exists_bump y.re hκ
  obtain ⟨b, hb, hbp, hb1, hbs⟩ := exists_bump y.im hκ
  have hwin : ∀ p ∈ T, ∀ (c : ℝ) (f : ℝ → ℝ), (∀ t, f t ≠ 0 → cdist (t - c) < κ) →
      ∀ t, |t| ≤ 1 / 2 → f (c + t) ≠ 0 → |t| < ε p / 2 := by
    intro p hp c f hf t ht hft
    have h1 := hf _ hft
    rw [add_sub_cancel_left] at h1
    have h2 := le_cdist ht
    have h3 : κ ≤ 2 * ε₀ ^ 2 := min_le_right _ _
    have h4 : ε₀ ^ 2 ≤ ε p ^ 2 := pow_le_pow_left₀ hε₀.le (hε₀le p hp) 2
    refine abs_lt_of_sq_lt_sq ?_ (by linarith [hε p (hTK p hp)])
    nlinarith
  rw [← wedgeW_eq_formWedge P hα hβ Φ Ψ ha hap ha1 hb hbp hb1]
  -- the weight is supported in the sheets
  have hsuppT : ∀ q, a (Φ.Φ q) * b (Ψ.Φ q) ≠ 0 → ∃ p ∈ T, q ∈ V p := by
    intro q hq
    by_contra hno
    push_neg at hno
    have h1 := has _ (left_ne_zero_of_mul hq)
    have h2 := hbs _ (right_ne_zero_of_mul hq)
    have h3 := hδ q hno
    have h4 : κ ≤ δ₀ / 2 := min_le_left _ _
    simp only [D] at h3
    linarith
  -- the densities
  set H : S.ι → ℂ → ℝ := fun k z => a (Φ.Φ ((S.chart k).symm z)) * b (Ψ.Φ ((S.chart k).symm z)) *
    cw (α.coeff k z) (β.coeff k z)
  have hhc : Continuous fun q => a (Φ.Φ q) * b (Ψ.Φ q) :=
    (Φ.continuous_comp hap ha).mul (Ψ.continuous_comp hbp hb)
  have hHc : ∀ k, ContinuousOn (H k) (S.chart k).target := fun k =>
    (hhc.comp_continuousOn (S.chart k).continuousOn_symm).mul
      (continuousOn_cw (α.smooth k).continuousOn (β.smooth k).continuousOn)
  have hcoc : ∀ i j z, z ∈ (transition S.chart i j).source →
      H i z = normSq (deriv (transition S.chart i j) z) * H j (transition S.chart i j z) := by
    intro i j z hz
    have hp : (S.chart j).symm (transition S.chart i j z) = (S.chart i).symm z :=
      (S.chart j).left_inv hz.2
    simp only [H, hp]
    rw [cw_chart_change α β i j hz]
    ring
  have hdecomp : ∀ i z, P.toPartitionOfUnity i ((S.chart i).symm z) *
      ((fun q => a (Φ.Φ q) * b (Ψ.Φ q)) ((S.chart i).symm z) *
        cw (α.coeff i z) (β.coeff i z)) =
      ∑ p ∈ T, P.toPartitionOfUnity i ((S.chart i).symm z) *
        ((V p).indicator 1 ((S.chart i).symm z) * H i z) := by
    intro i z
    by_cases hq : a (Φ.Φ ((S.chart i).symm z)) * b (Ψ.Φ ((S.chart i).symm z)) = 0
    · simp only [H, hq, zero_mul, mul_zero, Finset.sum_const_zero]
    obtain ⟨p₀, hp₀T, hp₀V⟩ := hsuppT _ hq
    rw [Finset.sum_eq_single p₀ (fun p hpT hne => by
      rw [indicator_of_notMem fun hV => (hdisj p hpT p₀ hp₀T hne).ne_of_mem hV hp₀V rfl]
      simp) (fun h => absurd hp₀T h), indicator_of_mem hp₀V]
    simp [H]
  unfold wedgeW
  rw [Finset.sum_congr rfl fun i _ => (integral_congr_ae (Eventually.of_forall (hdecomp i))).trans
    (integral_finset_sum _ fun p hp => integrableOn_loc_own P.toChartPartition i (hHc i)
      (hVo p (hTK p hp))), Finset.sum_comm]
  -- each sheet contributes its sign
  have hsheet : ∀ p ∈ T, ∑ i ∈ Finset.univ, ∫ z in (S.chart i).target,
      P.toPartitionOfUnity i ((S.chart i).symm z) *
        ((V p).indicator 1 ((S.chart i).symm z) * H i z) = (s p : ℝ) := by
    intro p hp
    have hpK := hTK p hp
    rw [sum_integral_loc P.toChartPartition hHc hcoc (hUo p hpK) (hCc p hpK) (hUC p hpK)
      (hCt p hpK)]
    have hH : ∀ w ∈ U p, H (ι p) w = a (G p w).re * b (G p w).im *
        cw (α.coeff (ι p) w) (β.coeff (ι p) w) := by
      intro w hw
      obtain ⟨m, n, h1, h2⟩ := hlift p hpK w hw
      simp only [H, h1, h2, periodic_add_int hap, periodic_add_int hbp]
    rw [setIntegral_congr_fun (hUo p hpK).measurableSet hH]
    exact sheet_integral (hUo p hpK) (hGd p hpK) (hinj p hpK) (hsign p hpK) (hGUo p hpK)
      (hε2 p hpK) (hsub p hpK) (hball p hpK) hap ha1 (hwin p hp y.re a has) hbp hb1
      (hwin p hp y.im b hbs)
  rw [Finset.sum_congr rfl hsheet]
  exact ⟨∑ p ∈ T, s p, by push_cast; rfl⟩

end ArithCoh.Theta
