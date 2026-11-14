module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesPlanar
public import RequestProject.Jorgenson.Degeneration.SurfaceChartChains

/-!
# Primitives modulo a period group, and periods of closed chart chains

For an index type `κ` and an additive subgroup `L ≤ (κ → ℂ)` (a "period group"), a function
`Ψ : ℂ → (κ → ℂ) ⧸ L` is a **primitive of `f : κ → ℂ → ℂ` modulo `L` on `U`** (`QPrim L f Ψ U`)
if near every point of `U` it is the class of a genuine vector primitive of `f`.

* `QPrim.of_hasDerivAt`, `QPrim.mono`, `QPrim.congr`, `QPrim.add`, `QPrim.add_const`,
  `QPrim.comp` (holomorphic change of variables);
* `qprim_log`: for `a ∈ L`, `z ↦ [a log z / 2πi]` is a primitive of `a / (2πi z)` modulo `L`
  on `ℂ ∖ {0}` (the branches of `log` differ by `2πi ℤ`);
* `QPrim.path`: the fundamental theorem of calculus along a `C¹` path, modulo `L`;
* `QPrim.sub_eq`: two primitives modulo `L` of the same function differ by a constant on a
  preconnected set; `QPrim.glue`: gluing along a preconnected overlap;
* **`chain_mem_of_qprim`**: on a surface with a holomorphic atlas, if `Φ : M → (κ → ℂ) ⧸ L` is,
  in every chart, a primitive modulo `L` of the coefficients of the differentials `ω j`, then the
  period vector `(∫_C ω j)_j` of every closed chart chain `C` lies in `L`.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Lattice

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Differentials

variable {κ : Type*} (L : AddSubgroup (κ → ℂ))

/-- The class of a vector modulo `L`. -/
abbrev qmk (v : κ → ℂ) : (κ → ℂ) ⧸ L := QuotientAddGroup.mk v

theorem qmk_add (v w : κ → ℂ) : qmk L (v + w) = qmk L v + qmk L w := rfl

theorem qmk_sub (v w : κ → ℂ) : qmk L (v - w) = qmk L v - qmk L w := rfl

theorem qmk_eq_zero_iff (v : κ → ℂ) : qmk L v = 0 ↔ v ∈ L := QuotientAddGroup.eq_zero_iff v

theorem qmk_surj (c : (κ → ℂ) ⧸ L) : ∃ v, qmk L v = c := QuotientAddGroup.mk_surjective c

/-- `Ψ` is a primitive of `f` modulo `L` on `U`. -/
def QPrim (f : κ → ℂ → ℂ) (Ψ : ℂ → (κ → ℂ) ⧸ L) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, ∃ P : κ → ℂ → ℂ, ∀ᶠ w in 𝓝 z,
    (∀ j, HasDerivAt (P j) (f j w) w) ∧ Ψ w = qmk L (fun j => P j w)

variable {L}

theorem QPrim.of_hasDerivAt {f : κ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) {P : κ → ℂ → ℂ}
    (hP : ∀ z ∈ U, ∀ j, HasDerivAt (P j) (f j z) z) :
    QPrim L f (fun z => qmk L (fun j => P j z)) U := fun z hz =>
  ⟨P, by filter_upwards [hU.mem_nhds hz] with w hw using ⟨hP w hw, rfl⟩⟩

theorem QPrim.mono {f : κ → ℂ → ℂ} {Ψ : ℂ → (κ → ℂ) ⧸ L} {U V : Set ℂ} (h : QPrim L f Ψ U)
    (hVU : V ⊆ U) : QPrim L f Ψ V := fun z hz => h z (hVU hz)

theorem QPrim.congr {f g : κ → ℂ → ℂ} {Ψ Ψ' : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ} (hU : IsOpen U)
    (h : QPrim L f Ψ U) (hf : ∀ z ∈ U, ∀ j, f j z = g j z) (hΨ : ∀ z ∈ U, Ψ z = Ψ' z) :
    QPrim L g Ψ' U := by
  intro z hz
  obtain ⟨P, hP⟩ := h z hz
  refine ⟨P, ?_⟩
  filter_upwards [hP, hU.mem_nhds hz] with w hw hwU
  exact ⟨fun j => hf w hwU j ▸ hw.1 j, (hΨ w hwU) ▸ hw.2⟩

theorem QPrim.add {f₁ f₂ : κ → ℂ → ℂ} {Ψ₁ Ψ₂ : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ}
    (h₁ : QPrim L f₁ Ψ₁ U) (h₂ : QPrim L f₂ Ψ₂ U) :
    QPrim L (fun j z => f₁ j z + f₂ j z) (fun z => Ψ₁ z + Ψ₂ z) U := by
  intro z hz
  obtain ⟨P₁, hP₁⟩ := h₁ z hz
  obtain ⟨P₂, hP₂⟩ := h₂ z hz
  refine ⟨fun j w => P₁ j w + P₂ j w, ?_⟩
  filter_upwards [hP₁, hP₂] with w hw₁ hw₂
  exact ⟨fun j => (hw₁.1 j).add (hw₂.1 j), by rw [hw₁.2, hw₂.2]; rfl⟩

theorem QPrim.add_const {f : κ → ℂ → ℂ} {Ψ : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ}
    (h : QPrim L f Ψ U) (c : (κ → ℂ) ⧸ L) : QPrim L f (fun z => Ψ z + c) U := by
  intro z hz
  obtain ⟨v, rfl⟩ := qmk_surj L c
  obtain ⟨P, hP⟩ := h z hz
  refine ⟨fun j w => P j w + v j, ?_⟩
  filter_upwards [hP] with w hw
  exact ⟨fun j => (hw.1 j).add_const _, by rw [hw.2]; rfl⟩

/-- **Change of variables.** -/
theorem QPrim.comp {f : κ → ℂ → ℂ} {Ψ : ℂ → (κ → ℂ) ⧸ L} {U V : Set ℂ} (hU : IsOpen U)
    (h : QPrim L f Ψ V) {T T' : ℂ → ℂ} (hT : ∀ z ∈ U, HasDerivAt T (T' z) z)
    (hTU : MapsTo T U V) :
    QPrim L (fun j z => T' z * f j (T z)) (fun z => Ψ (T z)) U := by
  intro z hz
  obtain ⟨P, hP⟩ := h (T z) (hTU hz)
  refine ⟨fun j w => P j (T w), ?_⟩
  have hc : Tendsto T (𝓝 z) (𝓝 (T z)) := (hT z hz).continuousAt.tendsto
  filter_upwards [hc.eventually hP, hU.mem_nhds hz] with w hw hwU
  refine ⟨fun j => ?_, hw.2⟩
  have := (hw.1 j).comp w (hT w hwU)
  simpa [mul_comm] using this

/-! ### The logarithm modulo a period group -/

/-- **The logarithm modulo `L`**: for `a ∈ L`, `z ↦ [a log z / 2πi]` is a primitive of
`a / (2πi z)` modulo `L` on `ℂ ∖ {0}`. -/
theorem qprim_log {a : κ → ℂ} (ha : a ∈ L) :
    QPrim L (fun j z => a j * (2 * Real.pi * I)⁻¹ * z⁻¹)
      (fun z => qmk L (fun j => a j * (2 * Real.pi * I)⁻¹ * log z)) {z | z ≠ 0} := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  by_cases hs : z ∈ slitPlane
  · refine ⟨fun j w => a j * (2 * Real.pi * I)⁻¹ * log w, ?_⟩
    filter_upwards [isOpen_slitPlane.mem_nhds hs] with w hw
    exact ⟨fun j => (hasDerivAt_log hw).const_mul _, rfl⟩
  · have hs' : -z ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push_neg at hs
      left
      have hre : z.re ≠ 0 := fun h => hz0 (Complex.ext h hs.2)
      simp only [neg_re]
      exact neg_pos.mpr (lt_of_le_of_ne hs.1 hre)
    refine ⟨fun j w => a j * (2 * Real.pi * I)⁻¹ * (log (-w) + Real.pi * I), ?_⟩
    have hcont : Tendsto (fun w : ℂ => -w) (𝓝 z) (𝓝 (-z)) := tendsto_neg z
    filter_upwards [hcont.eventually (isOpen_slitPlane.mem_nhds hs'),
      isOpen_ne.mem_nhds hz0] with w hw hw0
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := ((hasDerivAt_log hw).comp w (hasDerivAt_neg w)).add_const (Real.pi * I)
      have h2 := h1.const_mul (a j * (2 * Real.pi * I)⁻¹)
      convert h2 using 1
      field_simp
    · rw [QuotientAddGroup.eq]
      have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, I_ne_zero]
      rcases Stokes.log_eq_log_neg_add_or_sub (show w ≠ 0 from hw0) with he | he
      · have : (-(fun j => a j * (2 * Real.pi * I)⁻¹ * log w) +
            fun j => a j * (2 * Real.pi * I)⁻¹ * (log (-w) + Real.pi * I)) = 0 := by
          funext j; rw [he]; simp
        rw [this]; exact L.zero_mem
      · have : (-(fun j => a j * (2 * Real.pi * I)⁻¹ * log w) +
            fun j => a j * (2 * Real.pi * I)⁻¹ * (log (-w) + Real.pi * I)) = a := by
          funext j; rw [he]; simp only [Pi.add_apply, Pi.neg_apply]; field_simp; ring
        rw [this]; exact ha

/-! ### The fundamental theorem of calculus modulo `L` -/

/-- **FTC along a `C¹` path, modulo `L`.** -/
theorem QPrim.path {f : κ → ℂ → ℂ} {Ψ : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ} (h : QPrim L f Ψ U)
    (hf : ∀ j, ContinuousOn (f j) U) {c : ℝ → ℂ} (hc : ContDiff ℝ 1 c)
    (hm : MapsTo c (Icc 0 1) U) :
    Ψ (c 1) - Ψ (c 0) = qmk L (fun j => ∫ t in (0 : ℝ)..1, deriv c t * f j (c t)) := by
  have hcd : ∀ t, HasDerivAt c (deriv c t) t := fun t =>
    ((hc.differentiable (by norm_num)) t).hasDerivAt
  have hint : ∀ j, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
      IntervalIntegrable (fun t => deriv c t * f j (c t)) MeasureTheory.volume a b := by
    intro j a ha b hb
    apply ContinuousOn.intervalIntegrable
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc ha hb
    exact ((hc.continuous_deriv (by norm_num)).continuousOn.mul
      ((hf j).comp hc.continuous.continuousOn hm)).mono hsub
  set I : ℝ → κ → ℂ := fun s j => ∫ t in (0 : ℝ)..s, deriv c t * f j (c t)
  set G : Icc (0 : ℝ) 1 → (κ → ℂ) ⧸ L := fun s => Ψ (c s) - qmk L (I s)
  have hloc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨t₀, ht₀⟩
    obtain ⟨P, hP⟩ := h (c t₀) (hm ht₀)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hP
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuous_iff.mp hc.continuous t₀ ε hε
    have hev : ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 ⟨t₀, ht₀⟩, (s : ℝ) ∈ ball t₀ δ :=
      (continuous_subtype_val.tendsto _).eventually (isOpen_ball.mem_nhds (mem_ball_self hδ))
    filter_upwards [hev] with ⟨s, hs⟩ hsδ
    have hseg : ∀ u ∈ uIcc t₀ s, c u ∈ ball (c t₀) ε := by
      intro u hu
      apply hδc
      have : u ∈ ball t₀ δ := (convex_ball t₀ δ).segment_subset (mem_ball_self hδ) hsδ
        (by rw [segment_eq_uIcc]; exact hu)
      exact this
    have hftc : ∀ j, P j (c s) - P j (c t₀) = ∫ t in t₀..s, deriv c t * f j (c t) := by
      intro j
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u hu
        have := ((hball _ (hseg u hu)).1 j).comp u (hcd u)
        simpa [mul_comm] using this
      · exact hint j t₀ ht₀ s hs
    change Ψ (c s) - qmk L (I s) = Ψ (c t₀) - qmk L (I t₀)
    rw [(hball _ (hseg s right_mem_uIcc)).2, (hball _ (hseg t₀ left_mem_uIcc)).2,
      sub_eq_sub_iff_sub_eq_sub, ← qmk_sub, ← qmk_sub]
    congr 1
    funext j
    simp only [Pi.sub_apply, I]
    rw [hftc j, intervalIntegral.integral_interval_sub_left (hint j 0 ⟨le_rfl, zero_le_one⟩ s hs)
      (hint j 0 ⟨le_rfl, zero_le_one⟩ t₀ ht₀)]
  haveI : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h01 := hloc.apply_eq_of_preconnectedSpace ⟨1, by norm_num, le_rfl⟩ ⟨0, le_rfl, by norm_num⟩
  change Ψ (c 1) - qmk L (I 1) = Ψ (c 0) - qmk L (I 0) at h01
  have hI0 : I 0 = 0 := by funext j; simp [I]
  rw [hI0, sub_eq_sub_iff_sub_eq_sub] at h01
  rw [h01]
  simp [I]

/-! ### Uniqueness and gluing -/

/-- **Two primitives modulo `L` of the same function differ by a constant on a preconnected
set.** -/
theorem QPrim.sub_eq {f : κ → ℂ → ℂ} {Ψ₁ Ψ₂ : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ}
    (h₁ : QPrim L f Ψ₁ U) (h₂ : QPrim L f Ψ₂ U) (hU : IsPreconnected U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) : Ψ₁ z - Ψ₂ z = Ψ₁ w - Ψ₂ w := by
  set G : U → (κ → ℂ) ⧸ L := fun y => Ψ₁ y - Ψ₂ y
  have hloc : IsLocallyConstant G := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨y, hy⟩
    obtain ⟨P₁, hP₁⟩ := h₁ y hy
    obtain ⟨P₂, hP₂⟩ := h₂ y hy
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hP₁.and hP₂)
    have hconst : ∀ v ∈ ball y ε, ∀ j, P₁ j v - P₂ j v = P₁ j y - P₂ j y := by
      intro v hv j
      refine isOpen_ball.is_const_of_deriv_eq_zero (convex_ball y ε).isPreconnected
        (f := fun u => P₁ j u - P₂ j u) ?_ ?_ hv (mem_ball_self hε)
      · intro u hu
        exact (((hball u hu).1.1 j).differentiableAt.sub
          ((hball u hu).2.1 j).differentiableAt).differentiableWithinAt
      · intro u hu
        have := ((hball u hu).1.1 j).sub ((hball u hu).2.1 j)
        rw [show (fun u => P₁ j u - P₂ j u) = P₁ j - P₂ j from rfl, this.deriv, sub_self]; rfl
    have hev : ∀ᶠ v : U in 𝓝 ⟨y, hy⟩, (v : ℂ) ∈ ball y ε :=
      (continuous_subtype_val.tendsto _).eventually (isOpen_ball.mem_nhds (mem_ball_self hε))
    filter_upwards [hev] with ⟨v, hvU⟩ hv
    change Ψ₁ v - Ψ₂ v = Ψ₁ y - Ψ₂ y
    rw [(hball v hv).1.2, (hball v hv).2.2, (hball y (mem_ball_self hε)).1.2,
      (hball y (mem_ball_self hε)).2.2, ← qmk_sub, ← qmk_sub]
    congr 1
    funext j
    exact hconst v hv j
  haveI : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  exact hloc.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨w, hw⟩

/-- **Gluing primitives modulo `L` across a preconnected overlap.** -/
theorem QPrim.glue {f : κ → ℂ → ℂ} {Ψ₁ Ψ₂ : ℂ → (κ → ℂ) ⧸ L} {U₁ U₂ : Set ℂ}
    (h₁ : QPrim L f Ψ₁ U₁) (h₂ : QPrim L f Ψ₂ U₂) (o₁ : IsOpen U₁) (o₂ : IsOpen U₂)
    (hc : IsPreconnected (U₁ ∩ U₂)) (hne : (U₁ ∩ U₂).Nonempty) :
    ∃ c : (κ → ℂ) ⧸ L, ∃ Ψ : ℂ → (κ → ℂ) ⧸ L, QPrim L f Ψ (U₁ ∪ U₂) ∧
      (∀ z ∈ U₁, Ψ z = Ψ₁ z) ∧ ∀ z ∈ U₂, Ψ z = Ψ₂ z + c := by
  classical
  obtain ⟨z₀, hz₀⟩ := hne
  set c := Ψ₁ z₀ - Ψ₂ z₀
  have hconst : ∀ z ∈ U₁ ∩ U₂, Ψ₁ z = Ψ₂ z + c := by
    intro z hz
    have := (h₁.mono inter_subset_left).sub_eq (h₂.mono inter_subset_right) hc hz hz₀
    rw [← sub_eq_iff_eq_add', this]
  refine ⟨c, fun z => if z ∈ U₁ then Ψ₁ z else Ψ₂ z + c, ?_, fun z hz => by simp [hz],
    fun z hz => ?_⟩
  · intro z hz
    by_cases hz1 : z ∈ U₁
    · obtain ⟨P, hP⟩ := h₁ z hz1
      refine ⟨P, ?_⟩
      filter_upwards [hP, o₁.mem_nhds hz1] with w hw hw1
      exact ⟨hw.1, by simp only [hw1, if_true]; exact hw.2⟩
    · have hz2 : z ∈ U₂ := hz.resolve_left hz1
      obtain ⟨P, hP⟩ := (h₂.add_const c) z hz2
      refine ⟨P, ?_⟩
      filter_upwards [hP, o₂.mem_nhds hz2] with w hw hw2
      refine ⟨hw.1, ?_⟩
      by_cases h : w ∈ U₁
      · simp only [h, if_true]; rw [hconst w ⟨h, hw2⟩]; exact hw.2
      · simp only [h, if_false]; exact hw.2
  · by_cases h : z ∈ U₁
    · simp only [h, if_true]; exact hconst z ⟨h, hz⟩
    · simp [h]

/-! ### Periods of closed chart chains -/

theorem fin_telescope {G : Type*} [AddCommGroup G] (n : ℕ) (g : Fin (n + 1) → G) :
    ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have := ih (fun k => g k.castSucc)
    simp only [Fin.succ_castSucc] at this ⊢
    rw [this]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    abel

/-- **Periods of closed chains from a primitive modulo `L`.** If `Φ : M → (κ → ℂ) ⧸ L` is, in
every chart, a primitive modulo `L` of the coefficients of the differentials `ω j`, then the
period vector of every closed chart chain lies in `L`. -/
theorem chain_mem_of_qprim {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M}
    (ω : κ → Differential S ℂ) (Φ : M → (κ → ℂ) ⧸ L)
    (hΦ : ∀ i, QPrim L (fun j => coefficient (ω j) i) (fun z => Φ ((S.chart i).symm z))
      (S.chart i).target)
    {n : ℕ} (C : ChartChain S n) (hC : C.finish = C.start) :
    (fun j => C.integral (ω j)) ∈ L := by
  set s : Fin (n + 1) → M := fun k => (S.chart (C.index k)).symm (C.curve k 0)
  set e : Fin (n + 1) → M := fun k => (S.chart (C.index k)).symm (C.curve k 1)
  have hseg : ∀ k, Φ (e k) - Φ (s k) =
      qmk L (fun j => period (ω j) (C.index k) (C.curve k)) := by
    intro k
    have hm : MapsTo (C.curve k) (Icc 0 1) (S.chart (C.index k)).target := by
      have := C.mem k; rwa [uIcc_of_le zero_le_one] at this
    have := (hΦ (C.index k)).path (fun j => (coefficient_holomorphic (ω j) _).continuousOn)
      (C.smooth k) hm
    rw [this]
    rfl
  have hsum : qmk L (fun j => C.integral (ω j)) = ∑ k, (Φ (e k) - Φ (s k)) := by
    simp_rw [hseg]
    rw [show (∑ k, qmk L (fun j => period (ω j) (C.index k) (C.curve k))) =
      qmk L (∑ k, fun j => period (ω j) (C.index k) (C.curve k)) from
      (map_sum (QuotientAddGroup.mk' L) _ _).symm]
    congr 1
    funext j
    simp only [Finset.sum_apply, ChartChain.integral]
  have htel : ∑ k, (Φ (e k) - Φ (s k)) = 0 := by
    rw [Fin.sum_univ_castSucc]
    have hj : ∀ k : Fin n, Φ (e k.castSucc) = Φ (s k.succ) := fun k => by
      simp only [e, s]; rw [C.join k]
    simp_rw [hj]
    have := fin_telescope n (fun k => Φ (s k))
    have hfin : e (Fin.last n) = s 0 := hC
    rw [show (∑ k : Fin n, (Φ (s k.succ) - Φ (s k.castSucc))) = Φ (s (Fin.last n)) - Φ (s 0)
      from this, hfin]
    abel
  rw [← qmk_eq_zero_iff, hsum, htel]

end ArithCoh.Jorgenson.Degeneration.PairZero.Lattice
