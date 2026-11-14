module

public import RequestProject.Jorgenson.JoLu.ScalarCapDtNMode
public import RequestProject.Jorgenson.JoLu.ScalarCutCapped

/-!
# The scalar cap-pair DtN identification, part 2: one chart

For a chart function `g : ℂ → ℂ`, the scalar cap weights (`wq = 1`, `wm = capProfile' δ`,
`δ = capRadius L`) and a cut `|z| = r` (`S = log r`):

* **`hasSum_scCylDens`** (Parseval at every `s`): with `e^{2s} capProfile' δ (e^{s+iθ}) =
  e^{2φ(s)} = capE δ s`,
  `Σₙ [¼ |cmD − n cm|² + μ e^{2φ} |cm|²] = (2π)⁻¹ ∫ e^{2s} (|∂̄g|² + μ capProfile' |g|²) dθ`;
* `cm_tendsto_zero`: the modes `n ≠ 0` of a continuous `g` vanish at the tip;
* **`sc_chart_lower`**: `2π Σₙ scDiskEntry β n |γ⁰_r(g)ₙ|² ≤ ∫_{|z|<r} (|∂̄g|² + μ capProfile' |g|²)`,
  `β n = uₙ'(S)/uₙ(S)` (the decaying scalar mode solutions), with the twist-`0` trace
  coordinates `scCoord r g n = √(traceWeight n) · ĝₙ(r)`;
* **`sc_chart_upper`**: attainment up to `ε` on traces with finitely many modes, by
  `g = Σ_{n∈F} cₙ χ(log|z|) uₙ(log|z|) (z/|z|)ⁿ`.
-/

@[expose] public noncomputable section

open scoped Real ContDiff Topology InnerProductSpace
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean (localDbar dbarCoefficient)

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCapDtN

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.CappedSplit ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.Gluing.CapRobinDeriv ArithCoh.Jorgenson.JoLu.ScalarCapMode

/-! ### Parseval at fixed `s` -/

section Parseval

theorem exp_sq_mul_capProfile'_cyl (L s θ : ℝ) :
    Real.exp s ^ 2 * capProfile' (capRadius L) (cyl s θ) = capE (capRadius L) s := by
  rw [capProfile'_cyl, capE, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The scalar energy-plus-mass density of a chart function. -/
def scDiskDens (L μ : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖localDbar g z‖ ^ 2 + μ * (capProfile' (capRadius L) z * ‖g z‖ ^ 2)

/-- The modewise scalar density `¼ |cmD − n cm|² + μ e^{2φ} |cm|²`. -/
def scCylDens (L μ : ℝ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) : ℝ :=
  1 / 4 * ‖cmD g n s - (n : ℂ) * cm g n s‖ ^ 2 + μ * capE (capRadius L) s * ‖cm g n s‖ ^ 2

theorem scCylDens_nonneg {L μ : ℝ} (hμ : 0 ≤ μ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    0 ≤ scCylDens L μ g n s := by
  unfold scCylDens
  have := capE_pos (capRadius L) s
  positivity

theorem continuous_scCylDens {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (L μ : ℝ) (n : ℤ) :
    Continuous (scCylDens L μ g n) := by
  have hE := capE_continuous (capRadius_pos L)
  have h1 := continuous_cm hg n
  have h2 := continuous_cmD hg n
  unfold scCylDens
  fun_prop

theorem scDiskDens_nonneg {L μ : ℝ} (hμ : 0 ≤ μ) (g : ℂ → ℂ) (z : ℂ) :
    0 ≤ scDiskDens L μ g z := by
  unfold scDiskDens
  have := (capProfile'_pos (capRadius_pos L) z).le
  positivity

theorem continuous_scDiskDens {L μ : ℝ} {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) :
    Continuous (scDiskDens L μ g) := by
  have hd : Continuous (localDbar g) :=
    dbarCoefficient.continuous.comp (hg.continuous_fderiv one_ne_zero)
  unfold scDiskDens
  exact (hd.norm.pow 2).add
    (continuous_const.mul ((continuous_capProfile' L).mul (hg.continuous.norm.pow 2)))

/-- **Parseval at fixed `s`** for the scalar cap-disk density. -/
theorem hasSum_scCylDens {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (L μ s : ℝ) :
    HasSum (fun n => scCylDens L μ g n s) ((2 * π)⁻¹ * cylJ (scDiskDens L μ g) s) := by
  set E := capE (capRadius L) s
  have hS : Continuous (cylS g s) := (continuous_cylS hg).comp (Continuous.prodMk_right s)
  have hT : Continuous (cylT g s) := (continuous_cylT hg).comp (Continuous.prodMk_right s)
  have hF : Continuous fun θ => g (cyl s θ) := (continuous_cylF hg).comp (Continuous.prodMk_right s)
  have hbar : Continuous fun θ => cylS g s θ + Complex.I * cylT g s θ :=
    hS.add (continuous_const.mul hT)
  have h1 := hasSum_sq_fourierCoeffOn' hbar
  have h2 := hasSum_sq_fourierCoeffOn' hF
  simp only [fourierCoeffOn_cylBar hg] at h1
  have hnorm : ∀ θ, ‖cylS g s θ + Complex.I * cylT g s θ‖ ^ 2 =
      4 * Real.exp s ^ 2 * ‖localDbar g (cyl s θ)‖ ^ 2 := by
    intro θ
    rw [cylS_add_I_cylT hg, norm_mul, norm_mul, Complex.norm_conj, norm_cyl]
    norm_num
    ring
  simp only [hnorm] at h1
  have h := (h1.mul_left (1 / 4)).add (h2.mul_left (μ * E))
  convert h using 1
  have e1 : ∫ θ in -π..π, 4 * Real.exp s ^ 2 * ‖localDbar g (cyl s θ)‖ ^ 2 =
      4 * Real.exp s ^ 2 * ∫ θ in -π..π, ‖localDbar g (cyl s θ)‖ ^ 2 :=
    intervalIntegral.integral_const_mul _ _
  have hDc : Continuous fun θ => ‖localDbar g (cyl s θ)‖ ^ 2 := by
    have hc : Continuous fun θ => localDbar g (cyl s θ) :=
      (ArithCoh.Archimedean.dbarCoefficient.continuous.comp
        (hg.continuous_fderiv one_ne_zero)).comp ((continuous_cyl).comp (Continuous.prodMk_right s))
    exact hc.norm.pow 2
  have hGc : Continuous fun θ => ‖g (cyl s θ)‖ ^ 2 := hF.norm.pow 2
  have eJ : cylJ (scDiskDens L μ g) s =
      Real.exp s ^ 2 * (∫ θ in -π..π, ‖localDbar g (cyl s θ)‖ ^ 2) +
        μ * E * ∫ θ in -π..π, ‖g (cyl s θ)‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul (Real.exp s ^ 2)
        (fun θ => ‖localDbar g (cyl s θ)‖ ^ 2),
      ← intervalIntegral.integral_const_mul (μ * E) (fun θ => ‖g (cyl s θ)‖ ^ 2),
      ← intervalIntegral.integral_add
        (f := fun θ => Real.exp s ^ 2 * ‖localDbar g (cyl s θ)‖ ^ 2)
        (g := fun θ => μ * E * ‖g (cyl s θ)‖ ^ 2)
        ((continuous_const.mul hDc).intervalIntegrable _ _)
        ((continuous_const.mul hGc).intervalIntegrable _ _)]
    unfold cylJ scDiskDens
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [E, ← exp_sq_mul_capProfile'_cyl L s θ]
    ring
  rw [e1, eJ]
  ring

end Parseval

/-! ### The modes vanish at the tip -/

section Tip

theorem fourierCoeffOn_const_eq_zero (c : ℂ) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => c) n = 0 := by
  have e : (fun _ : ℝ => c) = fun θ : ℝ => c * Complex.exp (((0 : ℤ) : ℂ) * (θ * Complex.I)) := by
    funext θ; simp
  rw [e, fourierCoeffOn_const_mul', fourierCoeffOn_exp_mode, if_neg (Ne.symm hn), mul_zero]

/-- **The modes `n ≠ 0` of a continuous chart function vanish at the tip.** -/
theorem cm_tendsto_zero {g : ℂ → ℂ} (hg : Continuous g) {n : ℤ} (hn : n ≠ 0) :
    Tendsto (cm g n) atBot (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hηg⟩ := Metric.continuous_iff.1 hg 0 (ε / 2) (half_pos hε)
  rw [eventually_atBot]
  refine ⟨Real.log η - 1, fun s hs => ?_⟩
  have hc1 : Continuous fun θ => g (cyl s θ) - g 0 :=
    (hg.comp (continuous_cyl.comp (Continuous.prodMk_right s))).sub continuous_const
  have hsplit : cm g n s = fourierCoeffOn neg_pi_lt_pi (fun θ => g (cyl s θ) - g 0) n := by
    have e : (fun θ => g (cyl s θ)) = fun θ => (g (cyl s θ) - g 0) + g 0 := by
      funext θ; ring
    rw [cm, e, fourierCoeffOn_add' (k₁ := fun θ => g (cyl s θ) - g 0) (k₂ := fun _ => g 0) hc1
      continuous_const, fourierCoeffOn_const_eq_zero _ hn, add_zero]
  rw [dist_zero_right, hsplit]
  refine lt_of_le_of_lt (norm_fourierCoeffOn_le (M := ε / 2) (fun θ _ => ?_) n)
    (half_lt_self hε)
  have hd : dist (cyl s θ) 0 < η := by
    rw [dist_zero_right, norm_cyl, ← Real.exp_log hη]
    exact Real.exp_lt_exp.2 (by linarith)
  have := hηg _ hd
  rw [dist_eq_norm] at this
  exact this.le

end Tip

/-! ### One complex mode -/

section Mode

variable {L μ : ℝ}

/-- The Robin datum `β n = uₙ'(S)/uₙ(S)` of the scalar mode solutions at the cut `S`. -/
def scBeta (L μ : ℝ) (hμ : 0 ≤ μ) (S : ℝ) (n : ℤ) : ℝ :=
  scU' (capRadius_pos L) hμ n S / scU (capRadius_pos L) hμ n S

theorem scCylDens_eq_re_im (L μ : ℝ) (g : ℂ → ℂ) (n : ℤ) (s : ℝ) :
    scCylDens L μ g n s =
      scDens n μ (capE (capRadius L)) (fun s => (cm g n s).re) (fun s => (cmD g n s).re) s +
        scDens n μ (capE (capRadius L)) (fun s => (cm g n s).im) (fun s => (cmD g n s).im) s := by
  simp only [scCylDens, scDens, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

/-- **One complex mode** of a chart function. -/
theorem sc_cm_lower (hμ : 0 ≤ μ) {r : ℝ} (hr0 : 0 < r) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (n : ℤ) :
    ∃ err : ℝ → ℝ, Tendsto err atBot (𝓝 0) ∧ ∀ a ≤ Real.log r,
      1 / 4 * (scBeta L μ hμ (Real.log r) n - (n : ℝ)) * ‖cm g n (Real.log r)‖ ^ 2 + err a ≤
        ∫ s in a..Real.log r, scCylDens L μ g n s := by
  set S := Real.log r
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hcm : ∀ s ≤ S, ‖cm g n s‖ ≤ M := by
    intro s hs
    refine norm_fourierCoeffOn_le (fun θ _ => hM _ ?_) n
    rw [mem_closedBall, dist_zero_right, norm_cyl, ← Real.exp_log hr0]
    exact Real.exp_le_exp.mpr hs
  have hG := hasDerivAt_cm hg n
  have h0 : n ≠ 0 → Tendsto (cm g n) atBot (𝓝 0) := fun hn => cm_tendsto_zero hg.continuous hn
  obtain ⟨e₁, he₁, h₁⟩ := sc_mode_lower_tip (capRadius_pos L) hμ n S (M := M)
    (f := fun s => (cm g n s).re) (f' := fun s => (cmD g n s).re)
    (fun s => hasDerivAt_re_comp (hG s)) (Complex.continuous_re.comp (continuous_cmD hg n))
    (fun s hs => (Complex.abs_re_le_norm _).trans (hcm s hs))
    (fun hn => by simpa using (Complex.continuous_re.tendsto 0).comp (h0 hn))
  obtain ⟨e₂, he₂, h₂⟩ := sc_mode_lower_tip (capRadius_pos L) hμ n S (M := M)
    (f := fun s => (cm g n s).im) (f' := fun s => (cmD g n s).im)
    (fun s => hasDerivAt_im_comp (hG s)) (Complex.continuous_im.comp (continuous_cmD hg n))
    (fun s hs => (Complex.abs_im_le_norm _).trans (hcm s hs))
    (fun hn => by simpa using (Complex.continuous_im.tendsto 0).comp (h0 hn))
  refine ⟨fun a => e₁ a + e₂ a, by simpa using he₁.add he₂, fun a ha => ?_⟩
  have i₁ := h₁ a ha
  have i₂ := h₂ a ha
  have hE := capE_continuous (capRadius_pos L)
  have ci : ∀ (f f' : ℝ → ℝ), Continuous f → Continuous f' →
      IntervalIntegrable (scDens n μ (capE (capRadius L)) f f') volume a S := fun f f' hf hf' =>
    (continuous_scDens hE hf hf').intervalIntegrable _ _
  have hsum : ∫ s in a..S, scCylDens L μ g n s =
      (∫ s in a..S, scDens n μ (capE (capRadius L)) (fun s => (cm g n s).re)
          (fun s => (cmD g n s).re) s) +
        ∫ s in a..S, scDens n μ (capE (capRadius L)) (fun s => (cm g n s).im)
          (fun s => (cmD g n s).im) s := by
    rw [← intervalIntegral.integral_add
      (f := scDens n μ (capE (capRadius L)) (fun s => (cm g n s).re) (fun s => (cmD g n s).re))
      (g := scDens n μ (capE (capRadius L)) (fun s => (cm g n s).im) (fun s => (cmD g n s).im))
      (ci _ _ (Complex.continuous_re.comp (continuous_cm hg n))
        (Complex.continuous_re.comp (continuous_cmD hg n)))
      (ci _ _ (Complex.continuous_im.comp (continuous_cm hg n))
        (Complex.continuous_im.comp (continuous_cmD hg n)))]
    exact intervalIntegral.integral_congr fun s _ => scCylDens_eq_re_im L μ g n s
  rw [hsum]
  have hn : ‖cm g n S‖ ^ 2 = (cm g n S).re ^ 2 + (cm g n S).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [scBeta]
  rw [hn]
  linarith

end Mode

/-! ### One chart: the lower bound -/

section Chart

variable {L μ r : ℝ}

/-- **The finite mode sums are bounded by the disk energy.** -/
theorem sc_chart_lower_finset (hμ : 0 ≤ μ) (hr0 : 0 < r) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g)
    (F : Finset ℤ) :
    ∑ n ∈ F, 1 / 4 * (scBeta L μ hμ (Real.log r) n - (n : ℝ)) * ‖cm g n (Real.log r)‖ ^ 2 ≤
      (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
  set S := Real.log r
  choose err herr hle using fun n => sc_cm_lower (L := L) hμ hr0 hg n
  set A : ℤ → ℝ := fun n => 1 / 4 * (scBeta L μ hμ S n - (n : ℝ)) * ‖cm g n S‖ ^ 2
  have hΦ := continuous_scDiskDens (L := L) (μ := μ) hg
  have hJ0 : ∀ s, 0 ≤ cylJ (scDiskDens L μ g) s := fun s =>
    intervalIntegral.integral_nonneg neg_pi_lt_pi.le fun θ _ =>
      mul_nonneg (by positivity) (scDiskDens_nonneg hμ g _)
  have hbound : ∀ a ≤ S, ∑ n ∈ F, (A n + err n a) ≤
      (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
    intro a ha
    have hci : ∀ n, IntervalIntegrable (scCylDens L μ g n) volume a S := fun n =>
      (continuous_scCylDens hg L μ n).intervalIntegrable _ _
    calc ∑ n ∈ F, (A n + err n a) ≤ ∑ n ∈ F, ∫ s in a..S, scCylDens L μ g n s :=
          Finset.sum_le_sum fun n _ => hle n a ha
      _ = ∫ s in a..S, ∑ n ∈ F, scCylDens L μ g n s :=
          (intervalIntegral.integral_finset_sum fun n _ => hci n).symm
      _ ≤ ∫ s in a..S, (2 * π)⁻¹ * cylJ (scDiskDens L μ g) s := by
          refine intervalIntegral.integral_mono_on ha
            (by have := IntervalIntegrable.sum F fun n _ => hci n
                rwa [Finset.sum_fn] at this)
            ((continuous_const.mul (continuous_cylJ hΦ)).intervalIntegrable _ _) fun s _ => ?_
          exact sum_le_hasSum F (fun n _ => scCylDens_nonneg hμ g n s) (hasSum_scCylDens hg L μ s)
      _ = (2 * π)⁻¹ * ∫ s in Ioc a S, cylJ (scDiskDens L μ g) s := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le ha]
      _ ≤ (2 * π)⁻¹ * ∫ s in Iic S, cylJ (scDiskDens L μ g) s := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set (integrableOn_cylJ hΦ S)
            (Eventually.of_forall fun s => hJ0 s) Ioc_subset_Iic_self.eventuallyLE
      _ = (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
          rw [integral_Iic_eq_integral_Iio, integral_ball_eq hΦ hr0]
  have hlim : Tendsto (fun a => ∑ n ∈ F, (A n + err n a)) atBot (𝓝 (∑ n ∈ F, A n)) := by
    have := tendsto_finset_sum F fun n _ => (tendsto_const_nhds (x := A n)).add (herr n)
    simpa using this
  exact le_of_tendsto hlim (by filter_upwards [eventually_le_atBot S] with a ha using hbound a ha)

/-- The twist-`0` trace coordinates `√(traceWeight n) · ĝₙ(r)`. -/
def scCoord (r : ℝ) (g : ℂ → ℂ) (n : ℤ) : ℂ :=
  (Real.sqrt (traceWeight (n : ℝ)) : ℂ) * circleCoeff r g n

/-- The per-mode trace identity: `scDiskEntry β n |γ⁰_r(g)ₙ|² = ¼(β n − n)|cm(S)|²`. -/
theorem scDiskEntry_scCoord (β : ℤ → ℝ) (g : ℂ → ℂ) (n : ℤ) :
    scDiskEntry β n * ‖scCoord r g n‖ ^ 2 =
      1 / 4 * (β n - (n : ℝ)) * ‖cm g n (Real.log r)‖ ^ 2 := by
  have hw := traceWeight_pos (n : ℝ)
  have hE : scDiskEntry β n * traceWeight (n : ℝ) = 1 / 4 * (β n - (n : ℝ)) := by
    rw [scDiskEntry, div_mul_cancel₀ _ hw.ne']
  rw [scCoord, show circleCoeff r g n = cm g n (Real.log r) from rfl, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hw.le, ← hE]
  ring

/-- **The chart lower bound.** -/
theorem sc_chart_lower (hμ : 0 ≤ μ) (hr0 : 0 < r) {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) {V : ℝ}
    (hV : HasSum (fun n => scDiskEntry (scBeta L μ hμ (Real.log r)) n * ‖scCoord r g n‖ ^ 2) V) :
    2 * π * V ≤ ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
  have h : V ≤ (2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
    rw [← hV.tsum_eq]
    refine hV.summable.tsum_le_of_sum_le fun F => ?_
    simp only [scDiskEntry_scCoord]
    exact sc_chart_lower_finset hμ hr0 hg F
  have hpi : 0 < 2 * π := by positivity
  calc 2 * π * V ≤ 2 * π * ((2 * π)⁻¹ * ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z) :=
        mul_le_mul_of_nonneg_left h hpi.le
    _ = _ := by field_simp

/-- The scalar cap-pair energy-plus-mass of one chart as a disk integral. -/
theorem sc_wPair_add_eq_integral {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (r : ℝ) :
    wPair ArithCoh.Jorgenson.JoLu.ScalarCut.scalarWq r (localDbar g) (localDbar g) +
        μ * wPair (capProfile' (capRadius L)) r g g =
      ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z := by
  have hd : Continuous (localDbar g) :=
    dbarCoefficient.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have i1 : IntegrableOn (fun z => ArithCoh.Jorgenson.JoLu.ScalarCut.scalarWq z *
      ‖localDbar g z‖ ^ 2) (ball (0 : ℂ) r) :=
    (((ArithCoh.Jorgenson.JoLu.ScalarCut.continuous_scalarWq).mul
      (hd.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  have i2 : IntegrableOn (fun z => capProfile' (capRadius L) z * ‖g z‖ ^ 2) (ball (0 : ℂ) r) :=
    (((continuous_capProfile' L).mul (hg.continuous.norm.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall
  rw [wPair_self, wPair_self, ← integral_const_mul, ← integral_add i1 (i2.const_mul μ)]
  refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
  simp [ArithCoh.Jorgenson.JoLu.ScalarCut.scalarWq, scDiskDens]

end Chart

/-! ### One chart: attainment -/

section Attain

variable {L μ r : ℝ}

/-- The modewise density of a mode section with real profiles `Ψₙ`. -/
theorem scCylDens_capModeSection (F : Finset ℤ) (c : ℤ → ℂ) {Ψ Ψ' : ℤ → ℝ → ℝ}
    (hΨ : ∀ n, ContDiff ℝ ∞ (Ψ n)) {a : ℝ} (hΨ0 : ∀ n, ∀ s ≤ a, Ψ n s = 0)
    (hd : ∀ n s, HasDerivAt (Ψ n) (Ψ' n s) s) (n : ℤ) (s : ℝ) :
    scCylDens L μ (capModeSection F c Ψ) n s =
      if n ∈ F then ‖c n‖ ^ 2 * scDens n μ (capE (capRadius L)) (Ψ n) (Ψ' n) s else 0 := by
  set g := capModeSection F c Ψ
  have hg : ContDiff ℝ 1 g :=
    (capModeSection_contDiff F c hΨ hΨ0).of_le (by exact_mod_cast le_top)
  have hcm := cm_capModeSection F c Ψ n
  split_ifs with hn
  · have hG : ∀ s, cm g n s = c n * (Ψ n s : ℂ) := fun s => by rw [hcm, if_pos hn]
    have hG' : cmD g n s = c n * (Ψ' n s : ℂ) := by
      have h1 := hasDerivAt_cm hg n s
      have h2 : HasDerivAt (fun s => c n * (Ψ n s : ℂ)) (c n * (Ψ' n s : ℂ)) s :=
        ((hd n s).ofReal_comp).const_mul (c n)
      rw [show cm g n = fun s => c n * (Ψ n s : ℂ) from funext hG] at h1
      exact h1.unique h2
    rw [scCylDens, hG', hG s]
    rw [show c n * (Ψ' n s : ℂ) - (n : ℂ) * (c n * (Ψ n s : ℂ)) =
        c n * ((Ψ' n s - (n : ℝ) * Ψ n s : ℝ) : ℂ) by push_cast; ring, norm_ofReal_mul_sq,
      norm_ofReal_mul_sq, scDens]
    ring
  · have h0 : ∀ s, cm g n s = 0 := fun s => by rw [hcm, if_neg hn]
    have hD : cmD g n s = 0 := by
      have h1 := hasDerivAt_cm hg n s
      rw [show cm g n = fun _ => 0 from funext h0] at h1
      exact h1.unique (hasDerivAt_const s 0)
    simp [scCylDens, h0, hD]

/-- **Attainment up to `ε` on one chart.** -/
theorem sc_chart_upper (hμ : 0 ≤ μ) (hr0 : 0 < r) (F : Finset ℤ) (y : ℤ → ℂ)
    (hy : ∀ n ∉ F, y n = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → ℂ, ∃ _ : ContDiff ℝ ∞ g, (∀ n, scCoord r g n = y n) ∧
      ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z ≤
        2 * π * ∑ n ∈ F, scDiskEntry (scBeta L μ hμ (Real.log r)) n * ‖y n‖ ^ 2 + ε := by
  classical
  set δ := capRadius L
  have hδ : 0 < δ := capRadius_pos L
  set S := Real.log r
  set u : ℤ → ℝ → ℝ := fun n => scU hδ hμ n
  set u' : ℤ → ℝ → ℝ := fun n => scU' hδ hμ n
  set w : ℤ → ℝ := fun n => traceWeight (n : ℝ)
  have hw : ∀ n, 0 < w n := fun n => traceWeight_pos _
  set c : ℤ → ℂ := fun n => y n / ((Real.sqrt (w n) * u n S : ℝ) : ℂ)
  set Kc : ℝ := ∑ n ∈ F, ‖c n‖ ^ 2
  have hKc : 0 ≤ Kc := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hpi : 0 < 2 * π := by positivity
  set ε' : ℝ := ε / (2 * π * (1 + Kc))
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨a, L', hL', haS, hbound⟩ := sc_exists_tipCutoff_family hδ hμ S F hε'
  set χ : ℝ → ℝ := tipCutoff a L'
  set χ' : ℝ → ℝ := fun s => deriv Real.smoothTransition ((s - a) / L') / L'
  have hχ' : Continuous χ' :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
      ((continuous_id.sub continuous_const).div_const L')).div_const L'
  set Ψ : ℤ → ℝ → ℝ := fun n s => χ s * u n s
  set Ψ' : ℤ → ℝ → ℝ := fun n s => χ' s * u n s + χ s * u' n s
  have hΨ : ∀ n, ContDiff ℝ ∞ (Ψ n) := fun n =>
    (tipCutoff_contDiff a L').mul (scU_contDiff hδ hμ n)
  have hΨ0 : ∀ n, ∀ s ≤ a, Ψ n s = 0 := fun n s hs => by
    simp [Ψ, χ, (tipCutoff_zero_le hL' hs).1]
  have hd : ∀ n s, HasDerivAt (Ψ n) (Ψ' n s) s :=
    fun n s => (tipCutoff_hasDerivAt a L' s).mul (scU_hu hδ hμ n s)
  set g := capModeSection F c Ψ
  have hgs : ContDiff ℝ ∞ g := capModeSection_contDiff F c hΨ hΨ0
  have hg : ContDiff ℝ 1 g := hgs.of_le (by exact_mod_cast le_top)
  refine ⟨g, hgs, fun m => ?_, ?_⟩
  · -- the trace
    rw [scCoord, show circleCoeff r g m = cm g m S from rfl, cm_capModeSection F c Ψ m S]
    split_ifs with hm
    · have hχS : χ S = 1 := tipCutoff_one hL' haS
      have huS : u m S ≠ 0 := (scU_pos hδ hμ m S).ne'
      have hsq : Real.sqrt (w m) ≠ 0 := (Real.sqrt_pos.2 (hw m)).ne'
      have hreal : Real.sqrt (traceWeight (m : ℝ)) * Ψ m S = Real.sqrt (w m) * u m S := by
        simp only [Ψ, hχS, one_mul, w]
      rw [show ((Real.sqrt (traceWeight (m : ℝ)) : ℝ) : ℂ) * (c m * ((Ψ m S : ℝ) : ℂ)) =
          c m * ((Real.sqrt (traceWeight (m : ℝ)) * Ψ m S : ℝ) : ℂ) by push_cast; ring, hreal]
      simp only [c]
      exact div_mul_cancel₀ _ (by exact_mod_cast mul_ne_zero hsq huS)
    · rw [mul_zero, hy m hm]
  · -- the energy
    set D : ℤ → ℝ → ℝ := fun n => scDens n μ (capE δ) (Ψ n) (Ψ' n)
    have hdens : ∀ n s, scCylDens L μ g n s = if n ∈ F then ‖c n‖ ^ 2 * D n s else 0 :=
      fun n s => scCylDens_capModeSection (L := L) (μ := μ) F c hΨ hΨ0 hd n s
    have hJ : ∀ s, (2 * π)⁻¹ * cylJ (scDiskDens L μ g) s = ∑ n ∈ F, ‖c n‖ ^ 2 * D n s := by
      intro s
      have h1 := hasSum_scCylDens hg L μ s
      have h2 : HasSum (fun n => scCylDens L μ g n s) (∑ n ∈ F, ‖c n‖ ^ 2 * D n s) := by
        have : HasSum (fun n => scCylDens L μ g n s) (∑ n ∈ F, scCylDens L μ g n s) :=
          hasSum_sum_of_ne_finset_zero fun n hn => by rw [hdens, if_neg hn]
        convert this using 1
        exact Finset.sum_congr rfl fun n hn => by rw [hdens, if_pos hn]
      exact h1.unique h2
    have hD0 : ∀ n, ∀ s ≤ a, D n s = 0 := by
      intro n s hs
      obtain ⟨h1, h2⟩ := tipCutoff_zero_le hL' hs
      simp only [D, scDens, Ψ, Ψ', χ, χ', h1, h2]
      ring
    have hJ0 : ∀ s ≤ a, cylJ (scDiskDens L μ g) s = 0 := by
      intro s hs
      have := hJ s
      rw [Finset.sum_eq_zero fun n _ => by rw [hD0 n s hs, mul_zero]] at this
      have hpi' : (2 * π)⁻¹ ≠ 0 := inv_ne_zero hpi.ne'
      exact (mul_eq_zero.1 this).resolve_left hpi'
    have hΦ := continuous_scDiskDens (L := L) (μ := μ) hg
    have hDc : ∀ n, Continuous (D n) := fun n =>
      continuous_scDens (capE_continuous hδ) (hΨ n).continuous
        ((hχ'.mul (scU_continuous hδ hμ n)).add
          ((tipCutoff_contDiff a L').continuous.mul (scU'_continuous hδ hμ n)))
    have hint : ∫ z in ball (0 : ℂ) r, scDiskDens L μ g z =
        2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s := by
      rw [integral_ball_eq hΦ hr0, ← integral_Iic_eq_integral_Iio,
        setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Iic Ioc_subset_Iic_self
          (fun s hs => hJ0 s (by
            by_contra h
            exact hs.2 ⟨lt_of_not_ge h, hs.1⟩)),
        ← intervalIntegral.integral_of_le (by linarith)]
      have e : ∀ s, cylJ (scDiskDens L μ g) s = 2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * D n s := by
        intro s
        rw [← hJ s]; field_simp
      simp only [e]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum
        (f := fun n s => ‖c n‖ ^ 2 * D n s)
        (fun n _ => (continuous_const.mul (hDc n)).intervalIntegrable _ _)]
      congr 1
      exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_const_mul _ _
    have hBS : ∀ n ∈ F, ‖c n‖ ^ 2 * scB n (u n) (u' n) S =
        scDiskEntry (scBeta L μ hμ S) n * ‖y n‖ ^ 2 := by
      intro n _
      have huS : u n S ≠ 0 := (scU_pos hδ hμ n S).ne'
      have hc : ‖c n‖ ^ 2 = ‖y n‖ ^ 2 / (w n * u n S ^ 2) := by
        simp only [c, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs, mul_pow,
          Real.sq_sqrt (hw n).le]
      rw [hc, scB, scDiskEntry, scBeta]
      simp only [w, u, u'] at huS ⊢
      have := traceWeight_pos (n : ℝ)
      field_simp
    rw [hint]
    have hle : ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s ≤
        ∑ n ∈ F, scDiskEntry (scBeta L μ hμ S) n * ‖y n‖ ^ 2 + ε' * Kc := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      have hb := hbound n hn
      rw [← hBS n hn]
      have := sq_nonneg ‖c n‖
      nlinarith
    have hfin : 2 * π * (ε' * Kc) ≤ ε := by
      simp only [ε']
      rw [show 2 * π * (ε / (2 * π * (1 + Kc)) * Kc) = ε * (Kc / (1 + Kc)) by
        field_simp]
      have : Kc / (1 + Kc) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      nlinarith
    calc 2 * π * ∑ n ∈ F, ‖c n‖ ^ 2 * ∫ s in a..S, D n s
        ≤ 2 * π * (∑ n ∈ F, scDiskEntry (scBeta L μ hμ S) n * ‖y n‖ ^ 2 + ε' * Kc) :=
          mul_le_mul_of_nonneg_left hle hpi.le
      _ ≤ _ := by rw [mul_add]; linarith

end Attain

end ArithCoh.Jorgenson.JoLu.ScalarCapDtN
