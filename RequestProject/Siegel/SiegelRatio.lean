import RequestProject.Siegel.SiegelHolo

/-! # Openness, convexity, and the constant-ratio lemma on `𝔥_g`

* `siegel_posDef_nhds`: positive definiteness is an entrywise-open condition;
* `siegel_isOpen_line`, `siegelSpace_convex`;
* `siegel_ratio_const`: `‖f'‖ = ‖f‖` with `f` zero-free forces `f' = c f`, `‖c‖ = 1`.
-/

open Matrix Complex Filter
open scoped Topology ComplexOrder

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- Positive definiteness is an open condition (entrywise). -/
theorem siegel_posDef_nhds {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.PosDef) :
    ∃ ε > 0, ∀ Y' : Matrix (Fin g) (Fin g) ℝ, Y'.IsHermitian →
      (∀ i j, |Y' i j - Y i j| < ε) → Y'.PosDef := by
  rcases isEmpty_or_nonempty (Fin g) with hg | hg
  · refine ⟨1, one_pos, fun Y' hY' _ => PosDef.of_dotProduct_mulVec_pos hY' fun x hx => ?_⟩
    exact absurd (funext fun i => (hg.false i).elim) hx
  have hS : IsCompact (Metric.sphere (0 : Fin g → ℝ) 1) := isCompact_sphere 0 1
  obtain ⟨x₀, hx₀S⟩ : (Metric.sphere (0 : Fin g → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    simp [pi_norm_const]
  have hq : Continuous (fun x : Fin g → ℝ => star x ⬝ᵥ (Y *ᵥ x)) := by
    simp only [star_trivial]
    exact Continuous.dotProduct continuous_id (Continuous.matrix_mulVec continuous_const continuous_id)
  obtain ⟨u, huS, hu⟩ := hS.exists_isMinOn ⟨x₀, hx₀S⟩ hq.continuousOn
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at huS; simp at huS
  set m := star u ⬝ᵥ (Y *ᵥ u)
  have hm : 0 < m := hY.dotProduct_mulVec_pos hu0
  refine ⟨m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2 + 1)), by positivity, fun Y' hY' hclose => ?_⟩
  refine PosDef.of_dotProduct_mulVec_pos hY' fun x hx => ?_
  simp only [star_trivial] at *
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- lower bound for `Y`
  have h1 : m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (Y *ᵥ x) := by
    have hx' : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin g → ℝ) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hxn.ne']
    have := hu hx'
    simp only [Set.mem_setOf_eq] at this
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
    have e : x ⬝ᵥ (Y *ᵥ x) = ‖x‖ ^ 2 * (‖x‖⁻¹ * (‖x‖⁻¹ * x ⬝ᵥ (Y *ᵥ x))) := by
      field_simp
    rw [e, mul_comm m]; exact mul_le_mul_of_nonneg_left this (by positivity)
  -- perturbation bound
  have h2 : |x ⬝ᵥ ((Y' - Y) *ᵥ x)| ≤ (Fintype.card (Fin g) : ℝ) ^ 2 *
      (m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2 + 1))) * ‖x‖ ^ 2 := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i j : Fin g, |x i * ((Y' - Y) i j * x j)| ≤
        (m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2 + 1))) * ‖x‖ ^ 2 := by
      intro i j
      rw [abs_mul, abs_mul, Matrix.sub_apply]
      have hi : |x i| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
      have hj : |x j| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x j
      have hc := (hclose i j).le
      calc |x i| * (|Y' i j - Y i j| * |x j|) ≤ ‖x‖ * ((m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2
          + 1))) * ‖x‖) := by gcongr
        _ = _ := by ring
    calc ∑ i, |∑ j, x i * ((Y' - Y) i j * x j)| ≤ ∑ i, ∑ j : Fin g,
        (m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2 + 1))) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => this i j)
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have e2 : x ⬝ᵥ (Y' *ᵥ x) = x ⬝ᵥ (Y *ᵥ x) + x ⬝ᵥ ((Y' - Y) *ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]; ring
  rw [e2]
  have h3 := neg_abs_le (x ⬝ᵥ ((Y' - Y) *ᵥ x))
  have hc2 : (Fintype.card (Fin g) : ℝ) ^ 2 * (m / (2 * ((Fintype.card (Fin g) : ℝ) ^ 2 + 1)))
      < m := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_lt_mul_of_pos_right hc2 (pow_pos hxn 2)]


theorem siegelSpace_im_hermitian {Z : Matrix (Fin g) (Fin g) ℂ} (hZ : Zᵀ = Z) :
    (Z.map Complex.im).IsHermitian := by
  ext i j
  have := congrFun (congrFun hZ i) j
  simp only [Matrix.transpose_apply] at this
  simp [Matrix.conjTranspose_apply, this]

/-- Lines in `𝔥_g` have open parameter sets. -/
theorem siegel_isOpen_line {Z₀ W : Matrix (Fin g) (Fin g) ℂ} (h₀ : Z₀ᵀ = Z₀) (hW : Wᵀ = W) :
    IsOpen {t : ℂ | Z₀ + t • W ∈ siegelSpace g} := by
  have hsym : ∀ t : ℂ, (Z₀ + t • W)ᵀ = Z₀ + t • W := by
    intro t; rw [Matrix.transpose_add, Matrix.transpose_smul, h₀, hW]
  rw [isOpen_iff_mem_nhds]
  intro t₀ ht₀
  obtain ⟨ε, hε, hY⟩ := siegel_posDef_nhds ht₀.2
  have hcont : ∀ i j, Continuous (fun t : ℂ => ((Z₀ + t • W).map Complex.im) i j) := by
    intro i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ i j, |((Z₀ + t • W).map Complex.im) i j -
      ((Z₀ + t₀ • W).map Complex.im) i j| < ε := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    have := (hcont i j).continuousAt (x := t₀)
    rw [ContinuousAt, Metric.tendsto_nhds] at this
    filter_upwards [this ε hε] with t ht
    rwa [Real.dist_eq] at ht
  filter_upwards [hev] with t ht
  exact ⟨hsym t, hY _ (siegelSpace_im_hermitian (hsym t)) ht⟩

/-- `𝔥_g` is convex. -/
theorem siegelSpace_convex : Convex ℝ (siegelSpace g) := by
  intro Z₁ h₁ Z₂ h₂ a b ha hb hab
  have hsym : (a • Z₁ + b • Z₂)ᵀ = a • Z₁ + b • Z₂ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, h₁.1, h₂.1]
  refine ⟨hsym, PosDef.of_dotProduct_mulVec_pos (siegelSpace_im_hermitian hsym) fun x hx => ?_⟩
  have e : (a • Z₁ + b • Z₂).map Complex.im = a • Z₁.map Complex.im + b • Z₂.map Complex.im := by
    ext i j; simp
  rw [e, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have p1 := h₁.2.dotProduct_mulVec_pos hx
  have p2 := h₂.2.dotProduct_mulVec_pos hx
  rcases ha.lt_or_eq with ha' | rfl
  · nlinarith [mul_pos ha' p1, mul_nonneg hb p2.le]
  · simp only [zero_add] at hab; subst hab; simpa using p2

/-- **Constant ratio.** If `‖f'‖ = ‖f‖` on `𝔥_g` and `f` has no zeros, `f' = c f` with
`‖c‖ = 1` (maximum modulus on complex lines). -/
theorem siegel_ratio_const {f f' : (Fin g → Fin g → ℂ) → ℂ} (hf : SiegelHolo f)
    (hf' : SiegelHolo f') (hne : ∀ Z ∈ siegelSpace g, f Z ≠ 0)
    (hn : ∀ Z ∈ siegelSpace g, ‖f' Z‖ = ‖f Z‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Z ∈ siegelSpace g, f' Z = c * f Z := by
  rcases (siegelSpace g).eq_empty_or_nonempty with he | ⟨Z₀, hZ₀⟩
  · exact ⟨1, by simp, fun Z hZ => by simp [he] at hZ⟩
  refine ⟨f' Z₀ / f Z₀, by rw [norm_div, hn Z₀ hZ₀, div_self (norm_ne_zero_iff.mpr (hne Z₀ hZ₀))],
    fun Z hZ => ?_⟩
  set W := Z - Z₀
  have hW : Wᵀ = W := by simp only [W, Matrix.transpose_sub, hZ.1, hZ₀.1]
  set U := {t : ℂ | Z₀ + t • W ∈ siegelSpace g}
  have hUo : IsOpen U := siegel_isOpen_line hZ₀.1 hW
  have hUc : Convex ℝ U := by
    intro t₁ h₁ t₂ h₂ a b ha hb hab
    have := siegelSpace_convex h₁ h₂ ha hb hab
    simp only [U, Set.mem_setOf_eq]
    convert this using 1
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination (-(Z₀ i j)) * hab'
  set L : ℂ → (Fin g → Fin g → ℂ) := fun s i j => Z₀ i j + s * W i j
  have hL : ∀ s : ℂ, L s = Z₀ + s • W := fun s => rfl
  have hline : ∀ t : ℂ, DifferentiableAt ℂ L t := fun t => by
    simp only [L]; fun_prop
  have hd : ∀ {F : (Fin g → Fin g → ℂ) → ℂ}, SiegelHolo F →
      DifferentiableOn ℂ (fun s : ℂ => F (Z₀ + s • W)) U := by
    intro F hF t ht
    have := (hF (L t) ht).comp t (hline t).differentiableWithinAt (fun s hs => hs)
    exact this
  have hφ : DifferentiableOn ℂ (fun s : ℂ => f' (Z₀ + s • W) / f (Z₀ + s • W)) U :=
    (hd hf').div (hd hf) (fun s hs => hne _ hs)
  have h0 : (0 : ℂ) ∈ U := by simpa [U] using hZ₀
  have h1 : (1 : ℂ) ∈ U := by simpa [U, W] using hZ
  have hmax : IsMaxOn (norm ∘ fun s : ℂ => f' (Z₀ + s • W) / f (Z₀ + s • W)) U 0 := by
    intro s hs
    simp only [Set.mem_setOf_eq, Function.comp_apply, norm_div, hn _ hs, hn _ h0]
    rw [div_self (norm_ne_zero_iff.mpr (hne _ hs)), div_self (norm_ne_zero_iff.mpr (hne _ h0))]
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc.isPreconnected hUo hφ h0 hmax h1
  simp only [Function.const_apply, zero_smul, add_zero, one_smul, W, add_sub_cancel] at this
  rw [← this, div_mul_cancel₀ _ (hne Z hZ)]

end ArithCoh.Siegel
