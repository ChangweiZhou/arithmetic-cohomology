module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AreaPlanarMain

/-!
# Slit primitives for planar forms with a nonzero core period

For a planar form `ω` whose core period need not vanish, the primitive of `ω.f` is multivalued
around the holes. We cut along the horizontal line `im W = 3/4` through both holes:

* `UL`, `UU`: two open sets made of convex rectangles in `Dom`, covering the closed lower
  (resp. upper) half of the fundamental rectangle away from small discs around the holes, and
  overlapping in three thin strips (left of `p₁`, between the holes, right of `p₂`);
* `exists_slit_primitives`: primitives `Fl` on `UL`, `Fu` on `UU`, equal on the left strip and
  differing by constants `kB`, `kC` on the middle and right strips.

In the neck, `exists_neck_branches`: from the primitives `G(log z)` and `G₂(log(-z))` (through the
exponential strip) two primitives `Hu` on `HU τ` (the neck minus the negative imaginary axis) and
`Hl` on `HL τ` (minus the positive imaginary axis), equal on the negative real axis and differing
by a constant `κ` on the positive real axis.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### Primitives on convex sets and gluing -/

theorem convex_primitive {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    (hf : DifferentiableOn ℂ f U) : ∃ P : ℂ → ℂ, ∀ W ∈ U, HasDerivAt P (f W) W := by
  obtain ⟨P, hP⟩ := hc.exists_forall_hasDerivWithinAt (𝕜 := ℂ) hf
  exact ⟨P, fun W hW => (hP W hW).hasDerivAt (hU.mem_nhds hW)⟩

/-- Two primitives on a preconnected open set differ by a constant. -/
theorem primitive_const {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hc : IsPreconnected V)
    (hne : V.Nonempty) {F₁ F₂ : ℂ → ℂ} (h₁ : ∀ W ∈ V, HasDerivAt F₁ (f W) W)
    (h₂ : ∀ W ∈ V, HasDerivAt F₂ (f W) W) : ∃ c : ℂ, ∀ W ∈ V, F₂ W = F₁ W + c := by
  obtain ⟨c, G, -, hG1, hG2⟩ := primitive_glue (f := f) hV hV (by rwa [inter_self])
    (by rwa [inter_self]) h₁ h₂
  exact ⟨-c, fun W hW => by have := (hG1 W hW).symm.trans (hG2 W hW); rw [this]; ring⟩

/-- A primitive on a comb `A ∪ L ∪ M ∪ R` of four pieces with `L, M, R` pairwise disjoint, each
meeting `A` in a preconnected set. -/
theorem comb_primitive {f : ℂ → ℂ} {A L M R : Set ℂ} (hA : IsOpen A) (hL : IsOpen L)
    (hM : IsOpen M) (hR : IsOpen R)
    (hAL : IsPreconnected (A ∩ L)) (hAL' : (A ∩ L).Nonempty)
    (hAM : IsPreconnected (A ∩ M)) (hAM' : (A ∩ M).Nonempty)
    (hAR : IsPreconnected (A ∩ R)) (hAR' : (A ∩ R).Nonempty)
    (hLM : L ∩ M = ∅) (hLR : L ∩ R = ∅) (hMR : M ∩ R = ∅)
    (PA PL PM PR : ℂ → ℂ) (hPA : ∀ W ∈ A, HasDerivAt PA (f W) W)
    (hPL : ∀ W ∈ L, HasDerivAt PL (f W) W) (hPM : ∀ W ∈ M, HasDerivAt PM (f W) W)
    (hPR : ∀ W ∈ R, HasDerivAt PR (f W) W) :
    ∃ G : ℂ → ℂ, ∀ W ∈ A ∪ L ∪ M ∪ R, HasDerivAt G (f W) W := by
  obtain ⟨-, G2, hG2, -, -⟩ := primitive_glue hA hL hAL hAL' hPA hPL
  have e3 : (A ∪ L) ∩ M = A ∩ M := by rw [union_inter_distrib_right, hLM, union_empty]
  obtain ⟨-, G3, hG3, -, -⟩ := primitive_glue (hA.union hL) hM (by rw [e3]; exact hAM)
    (by rw [e3]; exact hAM') hG2 hPM
  have e4 : (A ∪ L ∪ M) ∩ R = A ∩ R := by
    rw [union_inter_distrib_right, union_inter_distrib_right, hLR, hMR, union_empty, union_empty]
  obtain ⟨-, G4, hG4, -, -⟩ := primitive_glue ((hA.union hL).union hM) hR (by rw [e4]; exact hAR)
    (by rw [e4]; exact hAR') hG3 hPR
  exact ⟨G4, hG4⟩

/-! ### The pieces of the cut -/

/-- The slab below the holes. -/
abbrev BotP : Set ℂ := orect (1 / 8) (11 / 8) (1 / 8) (3 / 4 - 1 / 63)
/-- The slab above the holes. -/
abbrev TopP : Set ℂ := orect (1 / 8) (11 / 8) (3 / 4 + 1 / 63) (11 / 8)
/-- The lower strips (left of `p₁`, between, right of `p₂`). -/
abbrev LeftL : Set ℂ := orect (1 / 8) (1 / 2 - 1 / 63) (3 / 4 - 1 / 50) (3 / 4 + 1 / 100)
abbrev MidL : Set ℂ := orect (1 / 2 + 1 / 63) (1 - 1 / 63) (3 / 4 - 1 / 50) (3 / 4 + 1 / 100)
abbrev RightL : Set ℂ := orect (1 + 1 / 63) (11 / 8) (3 / 4 - 1 / 50) (3 / 4 + 1 / 100)
/-- The upper strips. -/
abbrev LeftU : Set ℂ := orect (1 / 8) (1 / 2 - 1 / 63) (3 / 4 - 1 / 100) (3 / 4 + 1 / 50)
abbrev MidU : Set ℂ := orect (1 / 2 + 1 / 63) (1 - 1 / 63) (3 / 4 - 1 / 100) (3 / 4 + 1 / 50)
abbrev RightU : Set ℂ := orect (1 + 1 / 63) (11 / 8) (3 / 4 - 1 / 100) (3 / 4 + 1 / 50)

/-- The lower cut domain. -/
def UL : Set ℂ := BotP ∪ LeftL ∪ MidL ∪ RightL
/-- The upper cut domain. -/
def UU : Set ℂ := TopP ∪ LeftU ∪ MidU ∪ RightU

theorem isOpen_UL : IsOpen UL :=
  (((isOpen_orect _ _ _ _).union (isOpen_orect _ _ _ _)).union (isOpen_orect _ _ _ _)).union
    (isOpen_orect _ _ _ _)

theorem isOpen_UU : IsOpen UU :=
  (((isOpen_orect _ _ _ _).union (isOpen_orect _ _ _ _)).union (isOpen_orect _ _ _ _)).union
    (isOpen_orect _ _ _ _)

theorem BotP_Dom : BotP ⊆ Dom :=
  orect_subset_Dom le_rfl le_rfl le_rfl (by norm_num)
    (far_im (by norm_num) (Or.inl (by simp; norm_num)))
    (far_im (by norm_num) (Or.inl (by simp; norm_num)))
theorem TopP_Dom : TopP ⊆ Dom :=
  orect_subset_Dom le_rfl le_rfl (by norm_num) le_rfl
    (far_im (by norm_num) (Or.inr (by simp; norm_num)))
    (far_im (by norm_num) (Or.inr (by simp; norm_num)))
theorem LeftL_Dom : LeftL ⊆ Dom :=
  orect_subset_Dom le_rfl (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem MidL_Dom : MidL ⊆ Dom :=
  orect_subset_Dom (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem RightL_Dom : RightL ⊆ Dom :=
  orect_subset_Dom (by norm_num) le_rfl (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))
theorem LeftU_Dom : LeftU ⊆ Dom :=
  orect_subset_Dom le_rfl (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem MidU_Dom : MidU ⊆ Dom :=
  orect_subset_Dom (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))
    (far_re (by norm_num) (Or.inl (by simp; norm_num)))
theorem RightU_Dom : RightU ⊆ Dom :=
  orect_subset_Dom (by norm_num) le_rfl (by norm_num) (by norm_num)
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))
    (far_re (by norm_num) (Or.inr (by simp; norm_num)))

theorem UL_Dom : UL ⊆ Dom := by
  intro W hW
  rcases hW with ((h | h) | h) | h
  · exact BotP_Dom h
  · exact LeftL_Dom h
  · exact MidL_Dom h
  · exact RightL_Dom h

theorem UU_Dom : UU ⊆ Dom := by
  intro W hW
  rcases hW with ((h | h) | h) | h
  · exact TopP_Dom h
  · exact LeftU_Dom h
  · exact MidU_Dom h
  · exact RightU_Dom h

theorem convex_orect_inter' (a b c d a' b' c' d' : ℝ) :
    IsPreconnected (orect a b c d ∩ orect a' b' c' d') :=
  (convex_orect_inter a b c d a' b' c' d').isPreconnected

/-- **The slit primitives.** -/
theorem exists_slit_primitives {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Dom) :
    ∃ Fl Fu : ℂ → ℂ, ∃ kB kC : ℂ, (∀ W ∈ UL, HasDerivAt Fl (f W) W) ∧
      (∀ W ∈ UU, HasDerivAt Fu (f W) W) ∧ (∀ W ∈ LeftL ∩ LeftU, Fu W = Fl W) ∧
      (∀ W ∈ MidL ∩ MidU, Fu W = Fl W + kB) ∧ (∀ W ∈ RightL ∩ RightU, Fu W = Fl W + kC) := by
  obtain ⟨PB, hPB⟩ := orect_primitive hf BotP_Dom
  obtain ⟨PT, hPT⟩ := orect_primitive hf TopP_Dom
  obtain ⟨P1, hP1⟩ := orect_primitive hf LeftL_Dom
  obtain ⟨P2, hP2⟩ := orect_primitive hf MidL_Dom
  obtain ⟨P3, hP3⟩ := orect_primitive hf RightL_Dom
  obtain ⟨Q1, hQ1⟩ := orect_primitive hf LeftU_Dom
  obtain ⟨Q2, hQ2⟩ := orect_primitive hf MidU_Dom
  obtain ⟨Q3, hQ3⟩ := orect_primitive hf RightU_Dom
  have dre : ∀ {a b c d a' b' c' d' : ℝ}, b ≤ a' → orect a b c d ∩ orect a' b' c' d' = ∅ :=
    fun h => Set.disjoint_iff_inter_eq_empty.mp (disjoint_orect_re h)
  obtain ⟨Fl, hFl⟩ := comb_primitive (f := f) (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _) (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨1 / 4, 3 / 4 - 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨3 / 4, 3 / 4 - 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨5 / 4, 3 / 4 - 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (dre (by norm_num)) (dre (by norm_num)) (dre (by norm_num))
    PB P1 P2 P3 hPB hP1 hP2 hP3
  obtain ⟨Fu', hFu'⟩ := comb_primitive (f := f) (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _)
    (isOpen_orect _ _ _ _) (isOpen_orect _ _ _ _) (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨1 / 4, 3 / 4 + 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨3 / 4, 3 / 4 + 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (convex_orect_inter' _ _ _ _ _ _ _ _)
    ⟨⟨5 / 4, 3 / 4 + 1 / 55⟩, mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      mk_mem_orect (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
    (dre (by norm_num)) (dre (by norm_num)) (dre (by norm_num))
    PT Q1 Q2 Q3 hPT hQ1 hQ2 hQ3
  have hLl : ∀ W ∈ LeftL, W ∈ UL := fun W h => Or.inl (Or.inl (Or.inr h))
  have hMl : ∀ W ∈ MidL, W ∈ UL := fun W h => Or.inl (Or.inr h)
  have hRl : ∀ W ∈ RightL, W ∈ UL := fun W h => Or.inr h
  have hLu : ∀ W ∈ LeftU, W ∈ UU := fun W h => Or.inl (Or.inl (Or.inr h))
  have hMu : ∀ W ∈ MidU, W ∈ UU := fun W h => Or.inl (Or.inr h)
  have hRu : ∀ W ∈ RightU, W ∈ UU := fun W h => Or.inr h
  have strip : ∀ {a b : ℝ}, a < b → (orect a b (3 / 4 - 1 / 50) (3 / 4 + 1 / 100) ∩
      orect a b (3 / 4 - 1 / 100) (3 / 4 + 1 / 50)).Nonempty := fun {a b} hab =>
    ⟨⟨(a + b) / 2, 3 / 4⟩, mk_mem_orect (by linarith) (by linarith) (by norm_num) (by norm_num),
      mk_mem_orect (by linarith) (by linarith) (by norm_num) (by norm_num)⟩
  obtain ⟨cA, hcA⟩ := primitive_const (f := f) ((isOpen_orect _ _ _ _).inter (isOpen_orect _ _ _ _))
    (convex_orect_inter' _ _ _ _ _ _ _ _) (strip (by norm_num))
    (fun W hW => hFl W (hLl W hW.1)) (fun W hW => hFu' W (hLu W hW.2))
  set Fu : ℂ → ℂ := fun W => Fu' W - cA
  have hFu : ∀ W ∈ UU, HasDerivAt Fu (f W) W := fun W hW => (hFu' W hW).sub_const cA
  obtain ⟨kB, hkB⟩ := primitive_const (f := f) ((isOpen_orect _ _ _ _).inter (isOpen_orect _ _ _ _))
    (convex_orect_inter' _ _ _ _ _ _ _ _) (strip (by norm_num))
    (fun W hW => hFl W (hMl W hW.1)) (fun W hW => hFu W (hMu W hW.2))
  obtain ⟨kC, hkC⟩ := primitive_const (f := f) ((isOpen_orect _ _ _ _).inter (isOpen_orect _ _ _ _))
    (convex_orect_inter' _ _ _ _ _ _ _ _) (strip (by norm_num))
    (fun W hW => hFl W (hRl W hW.1)) (fun W hW => hFu W (hRu W hW.2))
  refine ⟨Fl, Fu, kB, kC, hFl, hFu, fun W hW => ?_, hkB, hkC⟩
  simp only [Fu, hcA W hW]; ring

/-! ### The neck branches -/

/-- The neck minus the negative imaginary axis. -/
def HU (τ : ℂ) : Set ℂ := {z | z ∈ NA τ ∧ (z.re ≠ 0 ∨ 0 < z.im)}
/-- The neck minus the positive imaginary axis. -/
def HL (τ : ℂ) : Set ℂ := {z | z ∈ NA τ ∧ (z.re ≠ 0 ∨ z.im < 0)}

theorem isOpen_HU (τ : ℂ) : IsOpen (HU τ) :=
  (isOpen_annulus 0 ‖τ‖ 1).inter ((isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_const continuous_im))

theorem isOpen_HL (τ : ℂ) : IsOpen (HL τ) :=
  (isOpen_annulus 0 ‖τ‖ 1).inter ((isOpen_ne_fun continuous_re continuous_const).union
    (isOpen_lt continuous_im continuous_const))

/-- The exponential strip of the neck. -/
abbrev NStrip (τ : ℂ) : Set ℂ := orect (Real.log ‖τ‖) 0 (-Real.pi) Real.pi

theorem exp_mem_NA {τ : ℂ} {ζ : ℂ} (h : ζ ∈ NStrip τ) (hτ0 : τ ≠ 0) :
    exp ζ ∈ NA τ ∧ -exp ζ ∈ NA τ := by
  rw [mem_orect] at h
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have e : ‖exp ζ‖ = Real.exp ζ.re := Complex.norm_exp ζ
  have h1 : ‖τ‖ < Real.exp ζ.re := by
    rw [← Real.exp_log ht]; exact Real.exp_lt_exp.mpr h.1
  have h2 : Real.exp ζ.re < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr h.2.1
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [sub_zero, norm_neg, e] <;> assumption

theorem log_mem_NStrip {τ : ℂ} (hτ0 : τ ≠ 0) {z : ℂ} (hz : z ∈ NA τ) (hs : z ∈ slitPlane) :
    log z ∈ NStrip τ := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have h1 : ‖τ‖ < ‖z‖ := by simpa using hz.1
  have h2 : ‖z‖ < 1 := by simpa using hz.2
  rw [mem_orect, log_re, log_im]
  refine ⟨Real.log_lt_log ht h1, Real.log_neg (by linarith) h2, neg_pi_lt_arg z, ?_⟩
  exact lt_of_le_of_ne (arg_le_pi z) (mem_slitPlane_iff_arg.mp hs).1

/-- **The neck branches.** -/
theorem exists_neck_branches {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (NA τ)) :
    ∃ Hu Hl : ℂ → ℂ, ∃ κ : ℂ, (∀ z ∈ HU τ, HasDerivAt Hu (h z) z) ∧
      (∀ z ∈ HL τ, HasDerivAt Hl (h z) z) ∧
      (∀ z ∈ NA τ, z.im = 0 → z.re < 0 → Hu z = Hl z) ∧
      (∀ z ∈ NA τ, z.im = 0 → 0 < z.re → Hu z = Hl z + κ) := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have hNo : IsOpen (NA τ) := isOpen_annulus 0 ‖τ‖ 1
  -- the two strip primitives
  have hd1 : DifferentiableOn ℂ (fun ζ => h (exp ζ) * exp ζ) (NStrip τ) := by
    intro ζ hζ
    have hA := (exp_mem_NA hζ hτ0).1
    exact (((hh _ hA).differentiableAt (hNo.mem_nhds hA)).comp ζ
      (differentiableAt_exp)).mul differentiableAt_exp |>.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun ζ => -(h (-exp ζ) * exp ζ)) (NStrip τ) := by
    intro ζ hζ
    have hA := (exp_mem_NA hζ hτ0).2
    exact ((((hh _ hA).differentiableAt (hNo.mem_nhds hA)).comp ζ
      (differentiableAt_exp.neg)).mul differentiableAt_exp).neg |>.differentiableWithinAt
  obtain ⟨G, hG⟩ := convex_primitive (isOpen_orect _ _ _ _) (convex_orect _ _ _ _) hd1
  obtain ⟨G₂, hG₂⟩ := convex_primitive (isOpen_orect _ _ _ _) (convex_orect _ _ _ _) hd2
  set Hn : ℂ → ℂ := fun z => G (log z)
  set Hp' : ℂ → ℂ := fun z => G₂ (log (-z))
  have hHn : ∀ z ∈ NA τ, z ∈ slitPlane → HasDerivAt Hn (h z) z := by
    intro z hz hs
    have hz0 : z ≠ 0 := slitPlane_ne_zero hs
    have := (hG _ (log_mem_NStrip hτ0 hz hs)).comp z (hasDerivAt_log hs)
    convert this using 1
    rw [exp_log hz0]; field_simp
  have hHp : ∀ z ∈ NA τ, -z ∈ slitPlane → HasDerivAt Hp' (h z) z := by
    intro z hz hs
    have hz0 : -z ≠ 0 := slitPlane_ne_zero hs
    have hz' : -z ∈ NA τ := ⟨by simpa using hz.1, by simpa using hz.2⟩
    have hl : HasDerivAt (fun z : ℂ => log (-z)) ((-z)⁻¹ * (-1)) z :=
      (hasDerivAt_log hs).comp z (hasDerivAt_neg z)
    have := (hG₂ _ (log_mem_NStrip hτ0 hz' hs)).comp z hl
    convert this using 1
    rw [exp_log hz0, neg_neg]
    have : z ≠ 0 := fun h => hz0 (by rw [h, neg_zero])
    field_simp
  -- the upper and lower half annuli
  have slit_of_im : ∀ z : ℂ, z.im ≠ 0 → z ∈ slitPlane ∧ -z ∈ slitPlane := fun z h =>
    ⟨Or.inr h, Or.inr (by simpa using h)⟩
  have half : ∀ (s : ℝ), s = 1 ∨ s = -1 → IsPreconnected {z : ℂ | z ∈ NA τ ∧ 0 < s * z.im} := by
    intro s hs
    have himg : {z : ℂ | z ∈ NA τ ∧ 0 < s * z.im} = (fun ζ => exp ζ) ''
        (if s = 1 then orect (Real.log ‖τ‖) 0 0 Real.pi else orect (Real.log ‖τ‖) 0 (-Real.pi) 0) := by
      ext z
      constructor
      · rintro ⟨hz, hpos⟩
        have hz0 : z ≠ 0 := by
          intro h0; have := hz.1; rw [h0] at this; simp at this; linarith
        refine ⟨log z, ?_, exp_log hz0⟩
        have hs' := log_mem_NStrip hτ0 hz (slit_of_im z (by
          intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos)).1
        rw [mem_orect] at hs'
        rcases hs with rfl | rfl
        · rw [if_pos rfl, mem_orect, log_im]
          rw [one_mul] at hpos
          refine ⟨hs'.1, hs'.2.1, ?_, ?_⟩
          · rcases (arg_nonneg_iff.mpr hpos.le).lt_or_eq with h1 | h1
            · exact h1
            · exfalso; have := arg_eq_zero_iff.mp h1.symm; linarith [this.2]
          · rw [← log_im]; exact hs'.2.2.2
        · rw [if_neg (by norm_num), mem_orect, log_im]
          have him : z.im < 0 := by linarith
          exact ⟨hs'.1, hs'.2.1, by rw [← log_im]; exact hs'.2.2.1, arg_neg_iff.mpr him⟩
      · rintro ⟨ζ, hζ, rfl⟩
        have hζ' : ζ ∈ NStrip τ := by
          rcases hs with rfl | rfl
          · rw [if_pos rfl, mem_orect] at hζ; rw [mem_orect]
            exact ⟨hζ.1, hζ.2.1, by linarith [hζ.2.2.1, Real.pi_pos], hζ.2.2.2⟩
          · rw [if_neg (by norm_num), mem_orect] at hζ; rw [mem_orect]
            exact ⟨hζ.1, hζ.2.1, hζ.2.2.1, by linarith [hζ.2.2.2, Real.pi_pos]⟩
        refine ⟨(exp_mem_NA hζ' hτ0).1, ?_⟩
        rw [exp_im]
        rcases hs with rfl | rfl
        · rw [if_pos rfl, mem_orect] at hζ
          have := Real.sin_pos_of_pos_of_lt_pi hζ.2.2.1 hζ.2.2.2
          rw [one_mul]; exact mul_pos (Real.exp_pos _) this
        · rw [if_neg (by norm_num), mem_orect] at hζ
          have := Real.sin_neg_of_neg_of_neg_pi_lt hζ.2.2.2 hζ.2.2.1
          nlinarith [Real.exp_pos ζ.re]
    rw [himg]
    split_ifs
    · exact ((convex_orect _ _ _ _).isPreconnected.image _ continuous_exp.continuousOn)
    · exact ((convex_orect _ _ _ _).isPreconnected.image _ continuous_exp.continuousOn)
  have hopen : ∀ s : ℝ, IsOpen {z : ℂ | z ∈ NA τ ∧ 0 < s * z.im} := fun s =>
    hNo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_im))
  have halfmem : ∀ z : ℂ, z.im ≠ 0 → z ∈ NA τ → z ∈ slitPlane ∧ -z ∈ slitPlane :=
    fun z h _ => slit_of_im z h
  have pt : ∀ s : ℝ, s = 1 ∨ s = -1 → ((s : ℂ) * (I / 2)) ∈ {z : ℂ | z ∈ NA τ ∧ 0 < s * z.im} := by
    intro s hs
    have hn : ‖(s : ℂ) * (I / 2)‖ = 1 / 2 := by
      rcases hs with rfl | rfl <;> simp
    refine ⟨⟨by rw [sub_zero, hn]; linarith, by rw [sub_zero, hn]; norm_num⟩, ?_⟩
    rcases hs with rfl | rfl <;> simp
  obtain ⟨cU, hcU⟩ := primitive_const (f := h) (hopen 1) (half 1 (Or.inl rfl)) ⟨_, pt 1 (Or.inl rfl)⟩
    (fun z hz => hHn z hz.1 (halfmem z (by intro h0; have h2 := hz.2; rw [h0, mul_zero] at h2; exact lt_irrefl _ h2) hz.1).1)
    (fun z hz => hHp z hz.1 (halfmem z (by intro h0; have h2 := hz.2; rw [h0, mul_zero] at h2; exact lt_irrefl _ h2) hz.1).2)
  set Hp : ℂ → ℂ := fun z => Hp' z - cU
  have hHp2 : ∀ z ∈ NA τ, -z ∈ slitPlane → HasDerivAt Hp (h z) z := fun z hz hs =>
    (hHp z hz hs).sub_const cU
  have hup : ∀ z ∈ NA τ, 0 < z.im → Hp z = Hn z := by
    intro z hz him
    simp only [Hp, hcU z ⟨hz, by rw [one_mul]; exact him⟩]; ring
  obtain ⟨κ', hκ'⟩ := primitive_const (f := h) (hopen (-1)) (half (-1) (Or.inr rfl))
    ⟨_, pt (-1) (Or.inr rfl)⟩
    (fun z hz => hHn z hz.1 (halfmem z (by intro h0; have h2 := hz.2; rw [h0, mul_zero] at h2; exact lt_irrefl _ h2) hz.1).1)
    (fun z hz => hHp2 z hz.1 (halfmem z (by intro h0; have h2 := hz.2; rw [h0, mul_zero] at h2; exact lt_irrefl _ h2) hz.1).2)
  have hlow : ∀ z ∈ NA τ, z.im < 0 → Hp z = Hn z + κ' := fun z hz him =>
    hκ' z ⟨hz, by linarith⟩
  classical
  set Hu : ℂ → ℂ := fun z => if 0 < z.re then Hn z else Hp z
  set Hl : ℂ → ℂ := fun z => if 0 < z.re then Hn z + κ' else Hp z
  refine ⟨Hu, Hl, -κ', ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases lt_trichotomy z.re 0 with hr | hr | hr
    · have he : Hu =ᶠ[𝓝 z] Hp := by
        filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hr] with w hw
        simp only [Hu, if_neg (not_lt.mpr hw.le)]
      exact (hHp2 z hz.1 (Or.inl (by simp; linarith))).congr_of_eventuallyEq he
    · have him : 0 < z.im := hz.2.resolve_left (by simp [hr])
      have he : Hu =ᶠ[𝓝 z] Hn := by
        filter_upwards [continuousAt_const.eventually_lt continuous_im.continuousAt him,
          hNo.mem_nhds hz.1] with w hw hwA
        simp only [Hu]; split_ifs
        · rfl
        · exact hup w hwA hw
      exact (hHn z hz.1 (Or.inr him.ne')).congr_of_eventuallyEq he
    · have he : Hu =ᶠ[𝓝 z] Hn := by
        filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hr] with w hw
        simp only [Hu, if_pos hw]
      exact (hHn z hz.1 (Or.inl hr)).congr_of_eventuallyEq he
  · intro z hz
    rcases lt_trichotomy z.re 0 with hr | hr | hr
    · have he : Hl =ᶠ[𝓝 z] Hp := by
        filter_upwards [continuous_re.continuousAt.eventually_lt continuousAt_const hr] with w hw
        simp only [Hl, if_neg (not_lt.mpr hw.le)]
      exact (hHp2 z hz.1 (Or.inl (by simp; linarith))).congr_of_eventuallyEq he
    · have him : z.im < 0 := hz.2.resolve_left (by simp [hr])
      have he : Hl =ᶠ[𝓝 z] fun w => Hn w + κ' := by
        filter_upwards [continuous_im.continuousAt.eventually_lt continuousAt_const him,
          hNo.mem_nhds hz.1] with w hw hwA
        simp only [Hl]; split_ifs
        · rfl
        · exact hlow w hwA hw
      exact ((hHn z hz.1 (Or.inr him.ne)).add_const κ').congr_of_eventuallyEq he
    · have he : Hl =ᶠ[𝓝 z] fun w => Hn w + κ' := by
        filter_upwards [continuousAt_const.eventually_lt continuous_re.continuousAt hr] with w hw
        simp only [Hl, if_pos hw]
      exact ((hHn z hz.1 (Or.inl hr)).add_const κ').congr_of_eventuallyEq he
  · intro z _ _ hr
    simp only [Hu, Hl, if_neg (not_lt.mpr hr.le)]
  · intro z _ _ hr
    simp only [Hu, Hl, if_pos hr]; ring

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
