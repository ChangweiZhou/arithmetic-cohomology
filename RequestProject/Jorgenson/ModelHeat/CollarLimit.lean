module

public import RequestProject.Jorgenson.ModelHeat.ConjugateFamily
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinder

/-!
# Jorgenson (4.13): the hyperbolic periodization converges to the parabolic one

* `conjGen_smul_conj`: `γ_ℓ^n (Q_ℓ u) = Q_ℓ (e^{nℓ} u)` for the explicit
  `Q_ℓ = [[1/√ℓ, -1/√ℓ], [√ℓ/2, √ℓ/2]] ∈ SL(2, ℝ)` (`conjQ`), hence
  `conjKernel_conjQ : conjKernel ℓ t (Q_ℓ z) (Q_ℓ w) = hypKernel ℓ t z w`: `conjKernel` is the
  `Γ_ℓ`-periodization `hypKernel` read through `Q_ℓ` (which sends the fixed points `0, ∞` of
  `z ↦ e^ℓ z` to the fixed points `-2/ℓ, 2/ℓ` of `γ_ℓ`; as `ℓ → 0` these run off to `∞`, the
  cusp of `Γ₀`). `tendstoUniformlyOn_hypKernel_conj` restates (4.13) for `hypKernel` itself.
* `dil_point`: the Fermi-coordinate cylinder of `Degeneration/HyperbolicCylinder.lean` is
  `Γ_ℓ`-equivariant, `e^{nℓ} · point ℓ r θ = point ℓ r (θ + n)`, so `hypKernel` in Fermi
  coordinates is `1`-periodic in `θ` (`hypKernel_point_periodic`).
* **(4.13)** `tendstoUniformlyOn_conjKernel`: as `ℓ → 0⁺` (indeed `ℓ → 0` in `[0, ∞)`),
  `conjKernel ℓ → parKernel` uniformly on `[t₀, t₁] × K_{R,η} × K_{R,η}` where
  `K_{R,η} = {z : |z| ≤ R, Im z ≥ η}`, `0 < η`, `0 < t₀` (these exhaust the compacts of
  `(0,∞) × ℍ × ℍ`). Pointwise form: `tendsto_conjKernel`.

Proof: joint continuity of `(ℓ, t, z, w) ↦ conjKernel ℓ t z w` on the compact
`[0, 1/(4 max(R,1))] × box` (termwise continuity plus the `ℓ`-uniform majorant
`e^{t₁}/(4πt₀) · w_R(n)` from `ConjugateFamily.conjTerm_le`), then Heine–Cantor.
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

/-! ### Relation to the Fermi-coordinate cylinder -/

theorem dil_point (ℓ r θ : ℝ) (n : ℤ) :
    dil ℓ n (Degeneration.Cylinder.point ℓ r θ) = Degeneration.Cylinder.point ℓ r (θ + n) := by
  apply UpperHalfPlane.ext
  rw [coe_dil, Degeneration.Cylinder.deck, mul_comm (n : ℝ) ℓ]

theorem hypKernel_point_periodic (ℓ t : ℝ) (z : ℍ) (r θ : ℝ) (n : ℤ) :
    hypKernel ℓ t z (Degeneration.Cylinder.point ℓ r (θ + n)) =
      hypKernel ℓ t z (Degeneration.Cylinder.point ℓ r θ) := by
  rw [← dil_point, hypKernel_dil_right]

/-! ### Conjugation to the dilation group -/

theorem gb_eq {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℤ) : gb ℓ n = 2 / ℓ * Real.sinh (n * ℓ / 2) := by
  have := mul_sinhc (n * ℓ / 2)
  unfold gb; field_simp; linarith

/-- The conjugating element `Q_ℓ = [[1/√ℓ, -1/√ℓ], [√ℓ/2, √ℓ/2]]`. -/
def conjQ (ℓ : ℝ) : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  if h : 0 < ℓ then
    ⟨!![1 / Real.sqrt ℓ, -1 / Real.sqrt ℓ; Real.sqrt ℓ / 2, Real.sqrt ℓ / 2], by
      rw [Matrix.det_fin_two_of]
      have : Real.sqrt ℓ ≠ 0 := (Real.sqrt_pos.mpr h).ne'
      field_simp; ring⟩
  else 1

theorem coe_conjQ_smul {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℍ) :
    ((conjQ ℓ • u : ℍ) : ℂ) = ((1 / Real.sqrt ℓ : ℝ) * u + (-1 / Real.sqrt ℓ : ℝ)) /
      ((Real.sqrt ℓ / 2 : ℝ) * u + (Real.sqrt ℓ / 2 : ℝ)) := by
  rw [coe_specialLinearGroup_apply]
  simp [conjQ, hℓ]

theorem add_one_ne_zero_of_im {x : ℂ} (hx : 0 < x.im) : x + 1 ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; linarith

/-- The Möbius identity behind the conjugation, in the coordinate `v = 2(u-1)/(ℓ(u+1))`. -/
theorem moebius_identity {ℓ E : ℝ} (hℓ : ℓ ≠ 0) (hE : E ≠ 0) {u : ℂ} (hu1 : u + 1 ≠ 0)
    (hu2 : (E : ℂ) ^ 2 * u + 1 ≠ 0) :
    (((E + E⁻¹) / 2 : ℝ) * (2 * (u - 1) / (ℓ * (u + 1))) + ((2 / ℓ * ((E - E⁻¹) / 2)) : ℝ)) /
      (((ℓ / 2 * ((E - E⁻¹) / 2)) : ℝ) * (2 * (u - 1) / (ℓ * (u + 1))) + ((E + E⁻¹) / 2 : ℝ)) =
      2 * ((E : ℂ) ^ 2 * u - 1) / (ℓ * ((E : ℂ) ^ 2 * u + 1)) := by
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE
  have hden : ((ℓ / 2 * ((E - E⁻¹) / 2)) : ℝ) * (2 * (u - 1) / (ℓ * (u + 1))) +
      ((E + E⁻¹) / 2 : ℝ) = ((E : ℂ) ^ 2 * u + 1) / ((E : ℂ) * (u + 1)) := by
    push_cast; field_simp; ring
  rw [hden, div_eq_div_iff (div_ne_zero hu2 (mul_ne_zero hE' hu1))
    (mul_ne_zero hℓ' hu2)]
  push_cast; field_simp; ring

/-- `γ_ℓ^n ∘ Q_ℓ = Q_ℓ ∘ (z ↦ e^{nℓ} z)`. -/
theorem conjGen_smul_conj {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℤ) (u : ℍ) :
    conjGen ℓ n • (conjQ ℓ • u) = conjQ ℓ • dil ℓ n u := by
  apply UpperHalfPlane.ext
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hs2 : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  have hQ : ∀ x : ℍ, ((conjQ ℓ • x : ℍ) : ℂ) = 2 * ((x : ℂ) - 1) / (ℓ * ((x : ℂ) + 1)) := by
    intro x
    have hx1 := add_one_ne_zero_of_im (show 0 < (x : ℂ).im from x.im_pos)
    have hsne : (Real.sqrt ℓ : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hℓc : (ℓ : ℂ) = (Real.sqrt ℓ : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hs2]
    rw [coe_conjQ_smul hℓ]
    push_cast
    rw [hℓc]
    field_simp
    ring
  set E := Real.exp (n * ℓ / 2)
  have hE : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (n * ℓ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcosh : ga ℓ n = (E + E⁻¹) / 2 := by
    unfold ga; rw [Real.cosh_eq, Real.exp_neg]
  have hsinh : Real.sinh (n * ℓ / 2) = (E - E⁻¹) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg]
  have hgc : gc ℓ n = ℓ / 2 * ((E - E⁻¹) / 2) := by unfold gc; rw [hsinh]
  have hgb : gb ℓ n = 2 / ℓ * ((E - E⁻¹) / 2) := by rw [gb_eq hℓ, hsinh]
  have hu1 := add_one_ne_zero_of_im (show 0 < (u : ℂ).im from u.im_pos)
  have hu2 : (E : ℂ) ^ 2 * u + 1 ≠ 0 := by
    apply add_one_ne_zero_of_im
    have : ((E : ℂ) ^ 2 * u).im = E ^ 2 * u.im := by
      rw [← Complex.ofReal_pow, Complex.im_ofReal_mul]; rfl
    rw [this]; exact mul_pos (by positivity) u.im_pos
  rw [coe_conjGen_smul, hQ, hQ, coe_dil, hE2, hcosh, hgb, hgc]
  push_cast
  have := moebius_identity hℓ.ne' hE.ne' hu1 hu2
  push_cast at this
  exact this

/-- `conjKernel` is the `Γ_ℓ`-periodization read through `Q_ℓ`. -/
theorem conjKernel_conjQ {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (z w : ℍ) :
    conjKernel ℓ t (conjQ ℓ • z) (conjQ ℓ • w) = hypKernel ℓ t z w := by
  unfold conjKernel hypKernel conjTerm hypTerm
  congr 1; funext n
  rw [conjGen_smul_conj hℓ, dist_smul]

/-! ### Joint continuity in `(ℓ, t, z, w)` -/

theorem continuous_ga (n : ℤ) : Continuous (fun ℓ : ℝ => ga ℓ n) := by
  unfold ga; fun_prop

theorem continuous_gb (n : ℤ) : Continuous (fun ℓ : ℝ => gb ℓ n) := by
  unfold gb
  exact continuous_const.mul (continuous_sinhc.comp (by fun_prop))

theorem continuous_gc (n : ℤ) : Continuous (fun ℓ : ℝ => gc ℓ n) := by
  unfold gc; fun_prop

theorem continuous_conjGen_smul {α : Type*} [TopologicalSpace α] (n : ℤ) {f : α → ℝ}
    {g : α → ℍ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun q => conjGen (f q) n • g q) := by
  rw [UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff]
  have e : (UpperHalfPlane.coe ∘ fun q => conjGen (f q) n • g q) =
      fun q => ((ga (f q) n : ℂ) * g q + gb (f q) n) / ((gc (f q) n : ℂ) * g q + ga (f q) n) :=
    funext fun q => coe_conjGen_smul _ _ _
  rw [e]
  have hA : Continuous (fun q => (ga (f q) n : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_ga n).comp hf)
  have hB : Continuous (fun q => (gb (f q) n : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_gb n).comp hf)
  have hC : Continuous (fun q => (gc (f q) n : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_gc n).comp hf)
  have hw : Continuous (fun q => (g q : ℂ)) := UpperHalfPlane.continuous_coe.comp hg
  exact ((hA.mul hw).add hB).div ((hC.mul hw).add hA)
    fun q => denom_ne (coe_conjGen_smul (f q) n (g q))

theorem continuousAt_conjTerm (n : ℤ) {x : ℝ × ℝ × ℍ × ℍ} (hx : 0 < x.2.1) :
    ContinuousAt (fun y : ℝ × ℝ × ℍ × ℍ => conjTerm y.1 y.2.1 y.2.2.1 y.2.2.2 n) x := by
  unfold conjTerm
  have h2 : Continuous (fun y : ℝ × ℝ × ℍ × ℍ => conjGen y.1 n • y.2.2.2) :=
    continuous_conjGen_smul n continuous_fst continuous_snd.snd.snd
  have h3 : Continuous (fun y : ℝ × ℝ × ℍ × ℍ => y.2.2.1) := continuous_snd.snd.fst
  have h4 : Continuous (fun y : ℝ × ℝ × ℍ × ℍ => dist y.2.2.1 (conjGen y.1 n • y.2.2.2)) :=
    h3.dist h2
  have hg : Continuous (fun y : ℝ × ℝ × ℍ × ℍ =>
      (y.2.1, dist y.2.2.1 (conjGen y.1 n • y.2.2.2))) :=
    continuous_snd.fst.prodMk h4
  have hK := continuousAt_heatKernel (p := (x.2.1, dist x.2.2.1 (conjGen x.1 n • x.2.2.2))) hx
  exact hK.comp (f := fun y : ℝ × ℝ × ℍ × ℍ => (y.2.1, dist y.2.2.1 (conjGen y.1 n • y.2.2.2)))
    hg.continuousAt

/-- The compact pieces `K_{R,η} = {z : |z| ≤ R, Im z ≥ η}` of `ℍ`. -/
def collarSet (R η : ℝ) : Set ℍ := {z | ‖(z : ℂ)‖ ≤ R ∧ η ≤ z.im}

theorem isCompact_collarSet (R : ℝ) {η : ℝ} (hη : 0 < η) : IsCompact (collarSet R η) := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | η ≤ z.im}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hsub : Metric.closedBall (0 : ℂ) R ∩ {z : ℂ | η ≤ z.im} ⊆ range UpperHalfPlane.coe :=
    fun z hz => ⟨⟨z, hη.trans_le hz.2⟩, rfl⟩
  have e : collarSet R η = UpperHalfPlane.coe ⁻¹' (Metric.closedBall (0 : ℂ) R ∩ {z | η ≤ z.im}) := by
    ext z; simp [collarSet, Metric.mem_closedBall, dist_zero_right]
  rw [e, UpperHalfPlane.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff hsub]
  exact hK

/-- The compact parameter boxes `[t₀, t₁] × K_{R,η} × K_{R,η}`. -/
def collarBox (R η t₀ t₁ : ℝ) : Set (ℝ × ℍ × ℍ) :=
  Icc t₀ t₁ ×ˢ (collarSet R η ×ˢ collarSet R η)

theorem isCompact_collarBox (R : ℝ) {η : ℝ} (hη : 0 < η) (t₀ t₁ : ℝ) :
    IsCompact (collarBox R η t₀ t₁) :=
  isCompact_Icc.prod ((isCompact_collarSet R hη).prod (isCompact_collarSet R hη))

/-- The admissible range `ℓ ∈ [0, ℓ_R]`, `ℓ_R = 1/(4 max(R,1))`. -/
def ellMax (R : ℝ) : ℝ := 1 / (4 * max R 1)

theorem ellMax_pos (R : ℝ) : 0 < ellMax R := by
  unfold ellMax; have : 0 < max R 1 := lt_max_of_lt_right one_pos; positivity

theorem ellMax_mul_le {ℓ R : ℝ} (hℓ : ℓ ∈ Icc 0 (ellMax R)) : ℓ * max R 1 ≤ 1 / 4 := by
  have h1 : 0 < max R 1 := lt_max_of_lt_right one_pos
  have := mul_le_mul_of_nonneg_right hℓ.2 h1.le
  unfold ellMax at this
  calc ℓ * max R 1 ≤ 1 / (4 * max R 1) * max R 1 := this
    _ = 1 / 4 := by field_simp

/-- Joint continuity of `(ℓ, t, z, w) ↦ conjKernel ℓ t z w` on `[0, ℓ_R] × box`. -/
theorem continuousOn_conjKernel {R η t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun x : ℝ × ℝ × ℍ × ℍ => conjKernel x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 (ellMax R) ×ˢ collarBox R η t₀ t₁) := by
  have hR1 : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine continuousOn_tsum
    (f := fun (n : ℤ) (x : ℝ × ℝ × ℍ × ℍ) => conjTerm x.1 x.2.1 x.2.2.1 x.2.2.2 n)
    (u := fun n => Real.exp t₁ / (4 * π * t₀) * latticeWeight (max R 1) n)
    (fun n x hx => (continuousAt_conjTerm n (ht₀.trans_le hx.2.1.1)).continuousWithinAt)
    ((summable_latticeWeight hR1).mul_left _) ?_
  intro n x hx
  obtain ⟨hℓ, ht, ⟨hz, -⟩, ⟨hw, -⟩⟩ := hx
  have ht' : 0 < x.2.1 := ht₀.trans_le ht.1
  rw [Real.norm_of_nonneg (conjTerm_nonneg ht' _ _ n)]
  refine (conjTerm_le hℓ.1 (ellMax_mul_le hℓ) ht' (hz.trans (le_max_left _ _))
    (hw.trans (le_max_left _ _)) n).trans ?_
  exact mul_le_mul_of_nonneg_right (timeFactor_le ht₀ ht) (latticeWeight_nonneg _ n)

/-- Heine–Cantor: joint continuity on `[0, ℓ₀] × K` with `K` compact gives uniform
convergence as `ℓ → 0` in `[0, ∞)`. -/
theorem tendstoUniformlyOn_of_continuousOn_prod {X : Type*} [MetricSpace X] {K : Set X}
    (hK : IsCompact K) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {F : ℝ × X → ℝ}
    (hF : ContinuousOn F (Icc 0 ℓ₀ ×ˢ K)) :
    TendstoUniformlyOn (fun ℓ x => F (ℓ, x)) (fun x => F (0, x)) (𝓝[≥] 0) K := by
  have hU := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hU
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hU ε hε
  have hev : ∀ᶠ ℓ in 𝓝[≥] (0 : ℝ), ℓ ∈ Ico 0 (min δ ℓ₀) :=
    Ico_mem_nhdsGE (lt_min hδ hℓ₀)
  filter_upwards [hev] with ℓ hℓ x hx
  refine h (0, x) ⟨⟨le_rfl, hℓ₀.le⟩, hx⟩ (ℓ, x)
    ⟨⟨hℓ.1, hℓ.2.le.trans (min_le_right _ _)⟩, hx⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hℓ.1]
  exact max_lt (hℓ.2.trans_le (min_le_left _ _)) hδ

/-- **Jorgenson (4.13)**: as `ℓ → 0` the (conjugated) hyperbolic periodization converges to the
parabolic periodization, uniformly on `[t₀, t₁] × K_{R,η} × K_{R,η}`. -/
theorem tendstoUniformlyOn_conjKernel {R η t₀ t₁ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀) :
    TendstoUniformlyOn (fun ℓ (p : ℝ × ℍ × ℍ) => conjKernel ℓ p.1 p.2.1 p.2.2)
      (fun p => parKernel p.1 p.2.1 p.2.2) (𝓝[≥] 0) (collarBox R η t₀ t₁) := by
  have h := tendstoUniformlyOn_of_continuousOn_prod (isCompact_collarBox R hη t₀ t₁)
    (ellMax_pos R) (F := fun x : ℝ × ℝ × ℍ × ℍ => conjKernel x.1 x.2.1 x.2.2.1 x.2.2.2)
    (continuousOn_conjKernel ht₀)
  simpa only [conjKernel_zero] using h

/-- (4.13) for `ℓ → 0⁺`. -/
theorem tendstoUniformlyOn_conjKernel_pos {R η t₀ t₁ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀) :
    TendstoUniformlyOn (fun ℓ (p : ℝ × ℍ × ℍ) => conjKernel ℓ p.1 p.2.1 p.2.2)
      (fun p => parKernel p.1 p.2.1 p.2.2) (𝓝[>] 0) (collarBox R η t₀ t₁) :=
  by
    have h := tendstoUniformlyOn_conjKernel (R := R) (t₁ := t₁) hη ht₀
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    exact fun ε hε => (h ε hε).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Pointwise (4.13). -/
theorem tendsto_conjKernel {t : ℝ} (ht : 0 < t) (z w : ℍ) :
    Tendsto (fun ℓ => conjKernel ℓ t z w) (𝓝[>] 0) (𝓝 (parKernel t z w)) := by
  have hmem : (t, z, w) ∈ collarBox (max ‖(z : ℂ)‖ ‖(w : ℂ)‖) (min z.im w.im) t t := by
    simp only [collarBox, collarSet, Set.mem_prod, Set.mem_setOf_eq, Set.mem_Icc]
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_max_left _ _, min_le_left _ _⟩,
      ⟨le_max_right _ _, min_le_right _ _⟩⟩
  have h := (tendstoUniformlyOn_conjKernel_pos (R := max ‖(z : ℂ)‖ ‖(w : ℂ)‖)
    (lt_min z.im_pos w.im_pos) ht).tendsto_at hmem
  exact h

/-- (4.13) for the original dilation-group kernel, read in the coordinates `Q_ℓ`:
`K_ℓ(t, Q_ℓ⁻¹ z, Q_ℓ⁻¹ w) → K_0(t, z, w)` uniformly on the boxes. -/
theorem tendstoUniformlyOn_hypKernel_conj {R η t₀ t₁ : ℝ} (hη : 0 < η) (ht₀ : 0 < t₀) :
    TendstoUniformlyOn
      (fun ℓ (p : ℝ × ℍ × ℍ) => hypKernel ℓ p.1 ((conjQ ℓ)⁻¹ • p.2.1) ((conjQ ℓ)⁻¹ • p.2.2))
      (fun p => parKernel p.1 p.2.1 p.2.2) (𝓝[>] 0) (collarBox R η t₀ t₁) := by
  refine (tendstoUniformlyOn_conjKernel_pos hη ht₀).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ p _
  show conjKernel ℓ p.1 p.2.1 p.2.2 = hypKernel ℓ p.1 ((conjQ ℓ)⁻¹ • p.2.1) ((conjQ ℓ)⁻¹ • p.2.2)
  rw [← conjKernel_conjQ hℓ, smul_inv_smul, smul_inv_smul]

end ArithCoh.Jorgenson.ModelHeat
