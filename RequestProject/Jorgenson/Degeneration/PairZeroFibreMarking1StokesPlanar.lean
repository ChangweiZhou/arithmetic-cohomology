module

public import RequestProject.Jorgenson.Degeneration.FayBaseTateRect
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Stokes tools for the genus-2 fibre marking

Generic planar complex analysis used to prove the Riemann bilinear relations on the plumbed
genus-2 fibre by a direct cut-surface computation.

* `rectBdry Φ x₀ x₁ y₀ y₁`: the counter-clockwise boundary integral of `Φ` around the rectangle
  `[x₀,x₁] × [y₀,y₁]`, in the edge form of Mathlib's
  `Complex.integral_boundary_rect_eq_zero_of_differentiableOn`;
* `rectBdry_eq_zero` (Cauchy), `rectBdry_split_re`, `rectBdry_split_im` (additivity),
  `rectBdry_hole` (a rectangle with one rectangular hole), `rectBdry_two_holes`;
* `rectBdry_eq_zero_of_primitive`: the boundary integral of a function with a primitive near the
  boundary vanishes;
* `annulus_primitive`: a holomorphic function on an annulus with vanishing circle integral has a
  primitive on the annulus (through the exponential strip);
* `rectBdry_eq_circleIntegral`: around a rectangle whose boundary lies in an annulus of
  holomorphy, the boundary integral is the circle integral;
* `circleIntegral_affine`, `circleIntegral_inversion`: changes of variables `W = p + εz` and
  `z = τ/u` in circle integrals;
* `primitive_glue`: gluing primitives across a preconnected overlap.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex intervalIntegral Metric
open scoped Interval

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### The rectangle boundary integral -/

/-- The counter-clockwise boundary integral of `Φ` around `[x₀,x₁] × [y₀,y₁]`. -/
def rectBdry (Φ : ℂ → ℂ) (x₀ x₁ y₀ y₁ : ℝ) : ℂ :=
  (∫ x : ℝ in x₀..x₁, Φ (x + y₀ * I)) - (∫ x : ℝ in x₀..x₁, Φ (x + y₁ * I)) +
    I * (∫ y : ℝ in y₀..y₁, Φ (x₁ + y * I)) - I * (∫ y : ℝ in y₀..y₁, Φ (x₀ + y * I))

/-- **Cauchy's theorem for a rectangle.** -/
theorem rectBdry_eq_zero {Φ : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hΦ : DifferentiableOn ℂ Φ ([[x₀, x₁]] ×ℂ [[y₀, y₁]])) : rectBdry Φ x₀ x₁ y₀ y₁ = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn Φ
    ((x₀ : ℂ) + y₀ * I) ((x₁ : ℂ) + y₁ * I) (by simpa using hΦ)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  simpa [rectBdry] using h

/-- Horizontal additivity: cutting along the vertical line `x = c`. Only continuity along the
two horizontal edges is needed (the new vertical edge cancels). -/
theorem rectBdry_split_re {Φ : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} (c : ℝ)
    (h₀ : ContinuousOn (fun x : ℝ => Φ (x + y₀ * I)) ([[x₀, c]] ∪ [[c, x₁]]))
    (h₁ : ContinuousOn (fun x : ℝ => Φ (x + y₁ * I)) ([[x₀, c]] ∪ [[c, x₁]])) :
    rectBdry Φ x₀ x₁ y₀ y₁ = rectBdry Φ x₀ c y₀ y₁ + rectBdry Φ c x₁ y₀ y₁ := by
  have i₀a : IntervalIntegrable (fun x : ℝ => Φ (x + y₀ * I)) MeasureTheory.volume x₀ c :=
    (h₀.mono subset_union_left).intervalIntegrable
  have i₀b : IntervalIntegrable (fun x : ℝ => Φ (x + y₀ * I)) MeasureTheory.volume c x₁ :=
    (h₀.mono subset_union_right).intervalIntegrable
  have i₁a : IntervalIntegrable (fun x : ℝ => Φ (x + y₁ * I)) MeasureTheory.volume x₀ c :=
    (h₁.mono subset_union_left).intervalIntegrable
  have i₁b : IntervalIntegrable (fun x : ℝ => Φ (x + y₁ * I)) MeasureTheory.volume c x₁ :=
    (h₁.mono subset_union_right).intervalIntegrable
  unfold rectBdry
  rw [← integral_add_adjacent_intervals i₀a i₀b, ← integral_add_adjacent_intervals i₁a i₁b]
  ring

/-- Vertical additivity: cutting along the horizontal line `y = c`. -/
theorem rectBdry_split_im {Φ : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ} (c : ℝ)
    (h₀ : ContinuousOn (fun y : ℝ => Φ (x₀ + y * I)) ([[y₀, c]] ∪ [[c, y₁]]))
    (h₁ : ContinuousOn (fun y : ℝ => Φ (x₁ + y * I)) ([[y₀, c]] ∪ [[c, y₁]])) :
    rectBdry Φ x₀ x₁ y₀ y₁ = rectBdry Φ x₀ x₁ y₀ c + rectBdry Φ x₀ x₁ c y₁ := by
  have i₀a : IntervalIntegrable (fun y : ℝ => Φ (x₀ + y * I)) MeasureTheory.volume y₀ c :=
    (h₀.mono subset_union_left).intervalIntegrable
  have i₀b : IntervalIntegrable (fun y : ℝ => Φ (x₀ + y * I)) MeasureTheory.volume c y₁ :=
    (h₀.mono subset_union_right).intervalIntegrable
  have i₁a : IntervalIntegrable (fun y : ℝ => Φ (x₁ + y * I)) MeasureTheory.volume y₀ c :=
    (h₁.mono subset_union_left).intervalIntegrable
  have i₁b : IntervalIntegrable (fun y : ℝ => Φ (x₁ + y * I)) MeasureTheory.volume c y₁ :=
    (h₁.mono subset_union_right).intervalIntegrable
  unfold rectBdry
  rw [← integral_add_adjacent_intervals i₀a i₀b, ← integral_add_adjacent_intervals i₁a i₁b]
  ring

/-- The closed rectangle minus an open sub-rectangle. -/
def holeRegion (x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℝ) : Set ℂ :=
  (Icc x₀ x₁ ×ℂ Icc y₀ y₁) \ (Ioo a₀ a₁ ×ℂ Ioo b₀ b₁)

theorem mem_holeRegion {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ x y : ℝ} (hx : x ∈ Icc x₀ x₁)
    (hy : y ∈ Icc y₀ y₁) (h : x ∉ Ioo a₀ a₁ ∨ y ∉ Ioo b₀ b₁) :
    (x : ℂ) + y * I ∈ holeRegion x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ := by
  refine ⟨?_, ?_⟩
  · rw [mem_reProdIm]; simpa using ⟨hx, hy⟩
  · rw [mem_reProdIm]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h h2

theorem continuousOn_horiz {Φ : ℂ → ℂ} {K : Set ℂ} (hΦ : ContinuousOn Φ K) {S : Set ℝ} {y : ℝ}
    (hS : ∀ x ∈ S, (x : ℂ) + y * I ∈ K) : ContinuousOn (fun x : ℝ => Φ (x + y * I)) S :=
  hΦ.comp (by fun_prop) (fun x hx => hS x hx)

theorem continuousOn_vert {Φ : ℂ → ℂ} {K : Set ℂ} (hΦ : ContinuousOn Φ K) {S : Set ℝ} {x : ℝ}
    (hS : ∀ y ∈ S, (x : ℂ) + y * I ∈ K) : ContinuousOn (fun y : ℝ => Φ (x + y * I)) S :=
  hΦ.comp (by fun_prop) (fun y hy => hS y hy)

theorem rectBdry_eq_zero_of_subset {Φ : ℂ → ℂ} {K : Set ℂ} (hΦ : DifferentiableOn ℂ Φ K)
    {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hK : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, (x : ℂ) + y * I ∈ K) :
    rectBdry Φ x₀ x₁ y₀ y₁ = 0 := by
  apply rectBdry_eq_zero
  apply hΦ.mono
  intro W hW
  rw [mem_reProdIm, uIcc_of_le hx, uIcc_of_le hy] at hW
  have := hK W.re hW.1 W.im hW.2
  rwa [re_add_im] at this

/-- **A rectangle with one rectangular hole**: if `Φ` is holomorphic on the closed rectangle
minus the open hole, the outer and inner boundary integrals agree. -/
theorem rectBdry_hole {Φ : ℂ → ℂ} {x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁ : ℝ} (hx₀ : x₀ ≤ a₀) (ha : a₀ ≤ a₁)
    (hx₁ : a₁ ≤ x₁) (hy₀ : y₀ ≤ b₀) (hb : b₀ ≤ b₁) (hy₁ : b₁ ≤ y₁)
    (hΦ : DifferentiableOn ℂ Φ (holeRegion x₀ x₁ y₀ y₁ a₀ a₁ b₀ b₁)) :
    rectBdry Φ x₀ x₁ y₀ y₁ = rectBdry Φ a₀ a₁ b₀ b₁ := by
  have hc := hΦ.continuousOn
  have hxx : x₀ ≤ x₁ := by linarith
  have hyy : y₀ ≤ y₁ := by linarith
  have nb₀ : y₀ ∉ Ioo b₀ b₁ := fun h => by linarith [h.1]
  have nb₁ : y₁ ∉ Ioo b₀ b₁ := fun h => by linarith [h.2]
  have na₀ : a₀ ∉ Ioo a₀ a₁ := fun h => lt_irrefl _ h.1
  have na₁ : a₁ ∉ Ioo a₀ a₁ := fun h => lt_irrefl _ h.2
  -- the horizontal edges of the outer rectangle lie in the region
  have hor : ∀ y ∈ ({y₀, y₁} : Set ℝ), ∀ S : Set ℝ, S ⊆ Icc x₀ x₁ →
      ContinuousOn (fun x : ℝ => Φ (x + y * I)) S := by
    intro y hy S hS
    apply continuousOn_horiz hc
    intro x hx
    rcases hy with rfl | rfl
    · exact mem_holeRegion (hS hx) ⟨le_rfl, hyy⟩ (Or.inr nb₀)
    · exact mem_holeRegion (hS hx) ⟨hyy, le_rfl⟩ (Or.inr nb₁)
  have ver : ∀ x ∈ ({a₀, a₁} : Set ℝ), ∀ S : Set ℝ, S ⊆ Icc y₀ y₁ →
      ContinuousOn (fun y : ℝ => Φ (x + y * I)) S := by
    intro x hx S hS
    apply continuousOn_vert hc
    intro y hy
    rcases hx with rfl | rfl
    · exact mem_holeRegion ⟨hx₀, by linarith⟩ (hS hy) (Or.inl na₀)
    · exact mem_holeRegion ⟨by linarith, hx₁⟩ (hS hy) (Or.inl na₁)
  have sub1 : [[x₀, a₀]] ∪ [[a₀, x₁]] ⊆ Icc x₀ x₁ := by
    rw [uIcc_of_le hx₀, uIcc_of_le (by linarith)]
    exact union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc hx₀ le_rfl)
  have sub2 : [[a₀, a₁]] ∪ [[a₁, x₁]] ⊆ Icc x₀ x₁ := by
    rw [uIcc_of_le ha, uIcc_of_le hx₁]
    exact union_subset (Icc_subset_Icc hx₀ (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
  have sub3 : [[y₀, b₀]] ∪ [[b₀, y₁]] ⊆ Icc y₀ y₁ := by
    rw [uIcc_of_le hy₀, uIcc_of_le (by linarith)]
    exact union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc hy₀ le_rfl)
  have sub4 : [[b₀, b₁]] ∪ [[b₁, y₁]] ⊆ Icc y₀ y₁ := by
    rw [uIcc_of_le hb, uIcc_of_le hy₁]
    exact union_subset (Icc_subset_Icc hy₀ (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)
  rw [rectBdry_split_re a₀ (hor y₀ (by simp) _ sub1) (hor y₁ (by simp) _ sub1),
    rectBdry_split_re a₁ (hor y₀ (by simp) _ sub2) (hor y₁ (by simp) _ sub2),
    rectBdry_split_im b₀ (ver a₀ (by simp) _ sub3) (ver a₁ (by simp) _ sub3),
    rectBdry_split_im b₁ (ver a₀ (by simp) _ sub4) (ver a₁ (by simp) _ sub4)]
  have z1 : rectBdry Φ x₀ a₀ y₀ y₁ = 0 :=
    rectBdry_eq_zero_of_subset hΦ hx₀ hyy fun x hx y hy =>
      mem_holeRegion ⟨hx.1, by linarith [hx.2]⟩ hy (Or.inl fun h => by linarith [h.1, hx.2])
  have z2 : rectBdry Φ a₁ x₁ y₀ y₁ = 0 :=
    rectBdry_eq_zero_of_subset hΦ hx₁ hyy fun x hx y hy =>
      mem_holeRegion ⟨by linarith [hx.1], hx.2⟩ hy (Or.inl fun h => by linarith [h.2, hx.1])
  have z3 : rectBdry Φ a₀ a₁ y₀ b₀ = 0 :=
    rectBdry_eq_zero_of_subset hΦ ha hy₀ fun x hx y hy =>
      mem_holeRegion ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨hy.1, by linarith [hy.2]⟩
        (Or.inr fun h => by linarith [h.1, hy.2])
  have z4 : rectBdry Φ a₀ a₁ b₁ y₁ = 0 :=
    rectBdry_eq_zero_of_subset hΦ ha hy₁ fun x hx y hy =>
      mem_holeRegion ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], hy.2⟩
        (Or.inr fun h => by linarith [h.2, hy.1])
  rw [z1, z2, z3, z4]
  ring

/-- **A rectangle with two rectangular holes side by side**, separated by the line `x = c`. -/
theorem rectBdry_two_holes {Φ : ℂ → ℂ} {x₀ x₁ y₀ y₁ c a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' : ℝ}
    (hx₀ : x₀ ≤ a₀) (ha : a₀ ≤ a₁) (hc₁ : a₁ ≤ c) (hc₂ : c ≤ a₀') (ha' : a₀' ≤ a₁')
    (hx₁ : a₁' ≤ x₁) (hy₀ : y₀ ≤ b₀) (hb : b₀ ≤ b₁) (hy₁ : b₁ ≤ y₁)
    (hy₀' : y₀ ≤ b₀') (hb' : b₀' ≤ b₁') (hy₁' : b₁' ≤ y₁)
    (hΦ₁ : DifferentiableOn ℂ Φ (holeRegion x₀ c y₀ y₁ a₀ a₁ b₀ b₁))
    (hΦ₂ : DifferentiableOn ℂ Φ (holeRegion c x₁ y₀ y₁ a₀' a₁' b₀' b₁')) :
    rectBdry Φ x₀ x₁ y₀ y₁ = rectBdry Φ a₀ a₁ b₀ b₁ + rectBdry Φ a₀' a₁' b₀' b₁' := by
  have hyy : y₀ ≤ y₁ := by linarith
  have nb₀ : y₀ ∉ Ioo b₀ b₁ := fun h => by linarith [h.1]
  have nb₁ : y₁ ∉ Ioo b₀ b₁ := fun h => by linarith [h.2]
  have nb₀' : y₀ ∉ Ioo b₀' b₁' := fun h => by linarith [h.1]
  have nb₁' : y₁ ∉ Ioo b₀' b₁' := fun h => by linarith [h.2]
  have hor : ∀ y, (y = y₀ ∨ y = y₁) →
      ContinuousOn (fun x : ℝ => Φ (x + y * I)) ([[x₀, c]] ∪ [[c, x₁]]) := by
    intro y hy
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    apply ContinuousOn.union_of_isClosed _ _ isClosed_Icc isClosed_Icc
    · apply continuousOn_horiz hΦ₁.continuousOn
      intro x hx
      rcases hy with rfl | rfl
      · exact mem_holeRegion hx ⟨le_rfl, hyy⟩ (Or.inr nb₀)
      · exact mem_holeRegion hx ⟨hyy, le_rfl⟩ (Or.inr nb₁)
    · apply continuousOn_horiz hΦ₂.continuousOn
      intro x hx
      rcases hy with rfl | rfl
      · exact mem_holeRegion hx ⟨le_rfl, hyy⟩ (Or.inr nb₀')
      · exact mem_holeRegion hx ⟨hyy, le_rfl⟩ (Or.inr nb₁')
  rw [rectBdry_split_re c (hor y₀ (Or.inl rfl)) (hor y₁ (Or.inr rfl)),
    rectBdry_hole hx₀ ha hc₁ hy₀ hb hy₁ hΦ₁, rectBdry_hole hc₂ ha' hx₁ hy₀' hb' hy₁' hΦ₂]

/-! ### Fundamental theorem of calculus along edges -/

/-- FTC along a horizontal segment. -/
theorem horiz_ftc {Φ G : ℂ → ℂ} {a b y : ℝ}
    (hG : ∀ x ∈ [[a, b]], HasDerivAt G (Φ (x + y * I)) (x + y * I))
    (hΦ : ContinuousOn (fun x : ℝ => Φ (x + y * I)) [[a, b]]) :
    (∫ x : ℝ in a..b, Φ (x + y * I)) = G (b + y * I) - G (a + y * I) := by
  apply integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => G (x + y * I))
  · intro x hx
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + y * I) 1 x := by
      simpa using (ofRealCLM.hasDerivAt (x := x)).add_const (y * I : ℂ)
    have := (hG x hx).scomp x h1
    simpa using this
  · exact hΦ.intervalIntegrable

/-- FTC along a vertical segment. -/
theorem vert_ftc {Φ G : ℂ → ℂ} {a b x : ℝ}
    (hG : ∀ y ∈ [[a, b]], HasDerivAt G (Φ (x + y * I)) (x + y * I))
    (hΦ : ContinuousOn (fun y : ℝ => Φ (x + y * I)) [[a, b]]) :
    I * (∫ y : ℝ in a..b, Φ (x + y * I)) = G (x + b * I) - G (x + a * I) := by
  rw [← intervalIntegral.integral_const_mul]
  apply integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => G (x + y * I))
  · intro y hy
    have h1 : HasDerivAt (fun y : ℝ => (x : ℂ) + y * I) I y := by
      simpa using ((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have := (hG y hy).scomp y h1
    simpa [mul_comm] using this
  · exact (continuousOn_const.mul hΦ).intervalIntegrable

/-- The boundary integral of a function with a primitive along the boundary vanishes. -/
theorem rectBdry_eq_zero_of_primitive {Φ G : ℂ → ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (hh : ∀ x ∈ [[x₀, x₁]], ∀ y, (y = y₀ ∨ y = y₁) →
      HasDerivAt G (Φ (x + y * I)) (x + y * I) ∧ ContinuousAt Φ (x + y * I))
    (hv : ∀ y ∈ [[y₀, y₁]], ∀ x, (x = x₀ ∨ x = x₁) →
      HasDerivAt G (Φ (x + y * I)) (x + y * I) ∧ ContinuousAt Φ (x + y * I)) :
    rectBdry Φ x₀ x₁ y₀ y₁ = 0 := by
  have ch : ∀ y, (y = y₀ ∨ y = y₁) → ContinuousOn (fun x : ℝ => Φ (x + y * I)) [[x₀, x₁]] :=
    fun y hy x hx => ((hh x hx y hy).2.comp_of_eq ((by fun_prop : Continuous
      (fun x : ℝ => (x : ℂ) + y * I)).continuousAt) rfl).continuousWithinAt
  have cv : ∀ x, (x = x₀ ∨ x = x₁) → ContinuousOn (fun y : ℝ => Φ (x + y * I)) [[y₀, y₁]] :=
    fun x hx y hy => ((hv y hy x hx).2.comp_of_eq ((by fun_prop : Continuous
      (fun y : ℝ => (x : ℂ) + y * I)).continuousAt) rfl).continuousWithinAt
  unfold rectBdry
  rw [horiz_ftc (G := G) (fun x hx => (hh x hx y₀ (Or.inl rfl)).1) (ch y₀ (Or.inl rfl)),
    horiz_ftc (G := G) (fun x hx => (hh x hx y₁ (Or.inr rfl)).1) (ch y₁ (Or.inr rfl)),
    vert_ftc (G := G) (fun y hy => (hv y hy x₁ (Or.inr rfl)).1) (cv x₁ (Or.inr rfl)),
    vert_ftc (G := G) (fun y hy => (hv y hy x₀ (Or.inl rfl)).1) (cv x₀ (Or.inl rfl))]
  ring

/-! ### Primitives on an annulus -/

/-- Every nonzero `u` has `log u = log (-u) ± πi`. -/
theorem log_eq_log_neg_add_or_sub {u : ℂ} (hu : u ≠ 0) :
    log u = log (-u) + Real.pi * I ∨ log u = log (-u) - Real.pi * I := by
  have hre : (log u).re = (log (-u)).re := by simp [log_re, norm_neg]
  by_cases h : 0 < u.im ∨ u.im = 0 ∧ u.re < 0
  · left
    have ha := arg_neg_eq_arg_sub_pi_iff.mpr h
    apply Complex.ext
    · simp [hre]
    · simp [log_im, ha]
  · right
    have h' : u.im < 0 ∨ u.im = 0 ∧ 0 < u.re := by
      push_neg at h
      rcases lt_trichotomy u.im 0 with hi | hi | hi
      · exact Or.inl hi
      · refine Or.inr ⟨hi, ?_⟩
        rcases lt_trichotomy u.re 0 with hr | hr | hr
        · exact absurd hr (not_lt.mpr (h.2 hi))
        · exact absurd (Complex.ext hr hi) hu
        · exact hr
      · exact absurd hi (not_lt.mpr h.1)
    have ha := arg_neg_eq_arg_add_pi_iff.mpr h'
    apply Complex.ext
    · simp [hre]
    · simp [log_im, ha]

/-- The open annulus `a < |W - p| < b`. -/
def annulus (p : ℂ) (a b : ℝ) : Set ℂ := {W | a < ‖W - p‖ ∧ ‖W - p‖ < b}

theorem isOpen_annulus (p : ℂ) (a b : ℝ) : IsOpen (annulus p a b) :=
  (isOpen_lt continuous_const ((continuous_id.sub continuous_const).norm)).inter
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const)

/-- **A holomorphic function on an annulus with vanishing circle integral has a primitive.** -/
theorem annulus_primitive {Φ : ℂ → ℂ} {p : ℂ} {a b r : ℝ} (ha : 0 < a) (har : a < r)
    (hrb : r < b) (hΦ : DifferentiableOn ℂ Φ (annulus p a b))
    (h0 : (∮ z in C(p, r), Φ z) = 0) :
    ∃ G : ℂ → ℂ, ∀ W ∈ annulus p a b, HasDerivAt G (Φ W) W := by
  set S : Set ℂ := {w : ℂ | Real.log a < w.re ∧ w.re < Real.log b} with hSdef
  have hSo : IsOpen S :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hSc : Convex ℝ S := (convex_Ioo (Real.log a) (Real.log b)).linear_preimage Complex.reLm
  have hb : 0 < b := by linarith
  -- `exp` maps the strip into the annulus
  have hexp : ∀ w ∈ S, p + exp w ∈ annulus p a b := by
    intro w hw
    have e : ‖p + exp w - p‖ = Real.exp w.re := by simp [norm_exp]
    refine ⟨?_, ?_⟩
    · rw [e, ← Real.exp_log ha]; exact Real.exp_lt_exp.mpr hw.1
    · rw [e, ← Real.exp_log hb]; exact Real.exp_lt_exp.mpr hw.2
  set ψ : ℂ → ℂ := fun w => Φ (p + exp w) * exp w with hψdef
  have hψ : DifferentiableOn ℂ ψ S := by
    intro w hw
    have hd : DifferentiableAt ℂ Φ (p + exp w) :=
      (hΦ _ (hexp w hw)).differentiableAt ((isOpen_annulus p a b).mem_nhds (hexp w hw))
    exact ((hd.comp w ((differentiableAt_exp).const_add p)).mul differentiableAt_exp)
      |>.differentiableWithinAt
  obtain ⟨P, hP⟩ := hSc.exists_forall_hasDerivWithinAt (𝕜 := ℂ) hψ
  have hP' : ∀ w ∈ S, HasDerivAt P (ψ w) w := fun w hw => (hP w hw).hasDerivAt (hSo.mem_nhds hw)
  have hshift : ∀ w ∈ S, w + 2 * Real.pi * I ∈ S := by
    intro w hw; simpa [hSdef] using hw
  -- periodicity of the strip primitive
  have hlogr : (Real.log r : ℂ) ∈ S := by
    refine ⟨?_, ?_⟩ <;> simp only [ofReal_re]
    · exact Real.log_lt_log ha har
    · exact Real.log_lt_log (by linarith) hrb
  have hval : P (Real.log r + 2 * Real.pi * I) - P (Real.log r) = 0 := by
    rw [← h0, circleIntegral]
    have hmem : ∀ θ : ℝ, (Real.log r : ℂ) + θ * I ∈ S := by
      intro θ; simpa [hSdef] using hlogr
    have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
      (f := fun θ : ℝ => P (Real.log r + θ * I))
      (f' := fun θ : ℝ => ψ (Real.log r + θ * I) * I) (fun θ _ => by
        have h1 : HasDerivAt (fun θ : ℝ => (Real.log r : ℂ) + θ * I) I θ := by
          simpa using ((ofRealCLM.hasDerivAt (x := θ)).mul_const I).const_add (Real.log r : ℂ)
        have := (hP' _ (hmem θ)).scomp θ h1
        simpa [mul_comm] using this) (by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.mul _ continuousOn_const
        exact hψ.continuousOn.comp (by fun_prop) (fun θ _ => hmem θ))
    simp only [ofReal_zero, zero_mul, add_zero] at key
    push_cast at key ⊢
    rw [← key]
    apply integral_congr
    intro θ _
    have hr0 : 0 < r := by linarith
    have he : exp ((Real.log r : ℂ) + θ * I) = circleMap 0 r θ := by
      rw [circleMap, exp_add, ← ofReal_exp, Real.exp_log hr0]; simp
    simp only [hψdef, he, deriv_circleMap, smul_eq_mul]
    rw [show p + circleMap 0 r θ = circleMap p r θ by simp [circleMap] ]
    ring
  have hper : ∀ w ∈ S, P (w + 2 * Real.pi * I) = P w := by
    have hd : DifferentiableOn ℂ (fun w => P (w + 2 * Real.pi * I) - P w) S := by
      intro w hw
      exact (((hP' _ (hshift w hw)).differentiableAt.comp w
        ((differentiableAt_id).add_const _)).sub (hP' w hw).differentiableAt).differentiableWithinAt
    have hd0 : S.EqOn (deriv (fun w => P (w + 2 * Real.pi * I) - P w)) 0 := by
      intro w hw
      have h1 : HasDerivAt (fun w => P (w + 2 * Real.pi * I) - P w)
          (ψ (w + 2 * Real.pi * I) * 1 - ψ w) w :=
        ((hP' _ (hshift w hw)).comp w ((hasDerivAt_id w).add_const _)).sub (hP' w hw)
      rw [h1.deriv]
      simp only [hψdef, mul_one, Pi.zero_apply]
      rw [exp_periodic w]
      ring
    have hpre : IsPreconnected S := hSc.isPreconnected
    intro w hw
    have := hSo.is_const_of_deriv_eq_zero hpre hd hd0 hw hlogr
    simp only at this
    rw [hval] at this
    exact sub_eq_zero.mp this
  -- the primitive on the annulus
  have hlogS : ∀ u : ℂ, a < ‖u‖ → ‖u‖ < b → log u ∈ S := by
    intro u h1 h2
    have hu : u ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    refine ⟨?_, ?_⟩ <;> rw [log_re]
    · exact Real.log_lt_log ha h1
    · exact Real.log_lt_log (norm_pos_iff.mpr hu) h2
  have halt : ∀ u : ℂ, a < ‖u‖ → ‖u‖ < b → P (log u) = P (log (-u) + Real.pi * I) := by
    intro u h1 h2
    have hu : u ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    rcases log_eq_log_neg_add_or_sub hu with h | h
    · rw [h]
    · rw [h]
      have hm : log (-u) - Real.pi * I ∈ S := by
        rw [← h]; exact hlogS u h1 h2
      have := hper _ hm
      rw [← this]
      congr 1
      ring
  refine ⟨fun W => P (log (W - p)), fun W hW => ?_⟩
  set u := W - p with hu
  have hWu1 : a < ‖u‖ := hW.1
  have hWu2 : ‖u‖ < b := hW.2
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hWu1; linarith
  by_cases hs : u ∈ slitPlane
  · have h1 : HasDerivAt (fun W => log (W - p)) (1 / u) W :=
      ((hasDerivAt_id W).sub_const p).clog hs
    have h2 := (hP' _ (hlogS u hWu1 hWu2)).comp W h1
    convert h2 using 1
    simp only [hψdef, exp_log hu0]
    rw [hu, add_sub_cancel]
    rw [← hu]
    field_simp
  · have hs' : -u ∈ slitPlane := by
      rw [mem_slitPlane_iff] at hs ⊢
      push_neg at hs
      refine Or.inl ?_
      simp only [neg_re]
      rcases hs.1.lt_or_eq with h | h
      · linarith
      · exact absurd (Complex.ext h hs.2) hu0
    have hev : (fun W => P (log (W - p))) =ᶠ[𝓝 W] fun W => P (log (-(W - p)) + Real.pi * I) := by
      filter_upwards [(isOpen_annulus p a b).mem_nhds hW] with W' hW'
      exact halt _ hW'.1 hW'.2
    have h1 : HasDerivAt (fun W => log (-(W - p)) + Real.pi * I) ((-1) / (-u)) W :=
      (((hasDerivAt_id W).sub_const p).neg.clog hs').add_const _
    have hS' : log (-u) + Real.pi * I ∈ S := by
      have hn : ‖-u‖ = ‖u‖ := norm_neg u
      have := hlogS (-u) (by rw [hn]; exact hWu1) (by rw [hn]; exact hWu2)
      simpa [hSdef] using this
    have h2 := (hP' _ hS').comp W h1
    refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [hψdef]
    rw [exp_add, exp_log (neg_ne_zero.mpr hu0), exp_pi_mul_I]
    rw [show p + -u * -1 = W by rw [hu]; ring]
    field_simp

/-! ### Rectangles around a hole versus circles -/

/-- The four closed edges of `[x₀,x₁] × [y₀,y₁]` lie in `K`. -/
def BdryIn (K : Set ℂ) (x₀ x₁ y₀ y₁ : ℝ) : Prop :=
  (∀ x ∈ [[x₀, x₁]], (x : ℂ) + y₀ * I ∈ K ∧ (x : ℂ) + y₁ * I ∈ K) ∧
    (∀ y ∈ [[y₀, y₁]], (x₀ : ℂ) + y * I ∈ K ∧ (x₁ : ℂ) + y * I ∈ K)

theorem rectBdry_sub_mul {Φ₁ Φ₂ : ℂ → ℂ} {K : Set ℂ} {x₀ x₁ y₀ y₁ : ℝ}
    (h₁ : ContinuousOn Φ₁ K) (h₂ : ContinuousOn Φ₂ K) (hK : BdryIn K x₀ x₁ y₀ y₁) (c : ℂ) :
    rectBdry (fun W => Φ₁ W - c * Φ₂ W) x₀ x₁ y₀ y₁ =
      rectBdry Φ₁ x₀ x₁ y₀ y₁ - c * rectBdry Φ₂ x₀ x₁ y₀ y₁ := by
  have ih : ∀ {Φ : ℂ → ℂ}, ContinuousOn Φ K → ∀ y, (y = y₀ ∨ y = y₁) →
      IntervalIntegrable (fun x : ℝ => Φ (x + y * I)) MeasureTheory.volume x₀ x₁ := by
    intro Φ hΦ y hy
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_horiz hΦ
    intro x hx
    rcases hy with rfl | rfl
    · exact (hK.1 x hx).1
    · exact (hK.1 x hx).2
  have iv : ∀ {Φ : ℂ → ℂ}, ContinuousOn Φ K → ∀ x, (x = x₀ ∨ x = x₁) →
      IntervalIntegrable (fun y : ℝ => Φ (x + y * I)) MeasureTheory.volume y₀ y₁ := by
    intro Φ hΦ x hx
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_vert hΦ
    intro y hy
    rcases hx with rfl | rfl
    · exact (hK.2 y hy).1
    · exact (hK.2 y hy).2
  unfold rectBdry
  rw [integral_sub (ih h₁ y₀ (Or.inl rfl)) ((ih h₂ y₀ (Or.inl rfl)).const_mul c),
    integral_sub (ih h₁ y₁ (Or.inr rfl)) ((ih h₂ y₁ (Or.inr rfl)).const_mul c),
    integral_sub (iv h₁ x₁ (Or.inr rfl)) ((iv h₂ x₁ (Or.inr rfl)).const_mul c),
    integral_sub (iv h₁ x₀ (Or.inl rfl)) ((iv h₂ x₀ (Or.inl rfl)).const_mul c),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

theorem bdryIn_annulus {p : ℂ} {a b x₀ x₁ y₀ y₁ : ℝ} (ha : 0 ≤ a) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hx₀ : x₀ < p.re - a) (hx₁ : p.re + a < x₁) (hy₀ : y₀ < p.im - a) (hy₁ : p.im + a < y₁)
    (hR : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ‖(x : ℂ) + y * I - p‖ < b) :
    BdryIn (annulus p a b) x₀ x₁ y₀ y₁ := by
  have him : ∀ x y : ℝ, |y - p.im| ≤ ‖(x : ℂ) + y * I - p‖ := fun x y => by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I - p); simpa using this
  have hre : ∀ x y : ℝ, |x - p.re| ≤ ‖(x : ℂ) + y * I - p‖ := fun x y => by
    have := Complex.abs_re_le_norm ((x : ℂ) + y * I - p); simpa using this
  rw [BdryIn, uIcc_of_le hx, uIcc_of_le hy]
  refine ⟨fun x hxm => ⟨⟨?_, hR x hxm y₀ ⟨le_rfl, hy⟩⟩, ⟨?_, hR x hxm y₁ ⟨hy, le_rfl⟩⟩⟩,
    fun y hym => ⟨⟨?_, hR x₀ ⟨le_rfl, hx⟩ y hym⟩, ⟨?_, hR x₁ ⟨hx, le_rfl⟩ y hym⟩⟩⟩
  · refine lt_of_lt_of_le ?_ (him x y₀); rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · refine lt_of_lt_of_le ?_ (him x y₁); rw [abs_of_pos (by linarith)]; linarith
  · refine lt_of_lt_of_le ?_ (hre x₀ y); rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
  · refine lt_of_lt_of_le ?_ (hre x₁ y); rw [abs_of_pos (by linarith)]; linarith

/-- **The boundary integral around a rectangle enclosing the inner circle of an annulus of
holomorphy equals the circle integral.** -/
theorem rectBdry_eq_circleIntegral {Φ : ℂ → ℂ} {p : ℂ} {a b r x₀ x₁ y₀ y₁ : ℝ} (ha : 0 < a)
    (har : a < r) (hrb : r < b) (hΦ : DifferentiableOn ℂ Φ (annulus p a b))
    (hx₀ : x₀ < p.re - a) (hx₁ : p.re + a < x₁) (hy₀ : y₀ < p.im - a) (hy₁ : p.im + a < y₁)
    (hR : ∀ x ∈ Icc x₀ x₁, ∀ y ∈ Icc y₀ y₁, ‖(x : ℂ) + y * I - p‖ < b) :
    rectBdry Φ x₀ x₁ y₀ y₁ = ∮ z in C(p, r), Φ z := by
  have hr0 : 0 < r := by linarith
  have hx : x₀ ≤ x₁ := by linarith
  have hy : y₀ ≤ y₁ := by linarith
  have hK := bdryIn_annulus ha.le hx hy hx₀ hx₁ hy₀ hy₁ hR
  set κ : ℂ := (2 * Real.pi * I)⁻¹ * ∮ z in C(p, r), Φ z with hκ
  have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hsph : sphere p r ⊆ annulus p a b := by
    intro W hW
    rw [mem_sphere, dist_eq_norm] at hW
    exact ⟨by rw [hW]; exact har, by rw [hW]; exact hrb⟩
  have hinvc : ContinuousOn (fun W : ℂ => (W - p)⁻¹) (annulus p a b) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro W hW h
    have := hW.1
    rw [h, norm_zero] at this
    linarith
  have hci : CircleIntegrable Φ p r :=
    (hΦ.continuousOn.mono hsph).circleIntegrable hr0.le
  have hci' : CircleIntegrable (fun W : ℂ => (W - p)⁻¹) p r :=
    (hinvc.mono hsph).circleIntegrable hr0.le
  have hcirc : (∮ z in C(p, r), (Φ z - κ * (z - p)⁻¹)) = 0 := by
    have hs := circleIntegral.integral_sub hci (hci'.const_fun_smul (a := κ))
    simp only [smul_eq_mul] at hs
    rw [hs, circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball
        (by simpa using hr0)]
    rw [hκ]
    field_simp
    ring
  have hΨ : DifferentiableOn ℂ (fun W => Φ W - κ * (W - p)⁻¹) (annulus p a b) := by
    apply hΦ.sub
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.inv (by fun_prop)
    intro W hW h
    have := hW.1
    rw [h, norm_zero] at this
    linarith
  obtain ⟨G, hG⟩ := annulus_primitive ha har hrb hΨ hcirc
  have hzero : rectBdry (fun W => Φ W - κ * (W - p)⁻¹) x₀ x₁ y₀ y₁ = 0 := by
    apply rectBdry_eq_zero_of_primitive (G := G)
    · intro x hxm y hyv
      have hm : (x : ℂ) + y * I ∈ annulus p a b := by
        rcases hyv with rfl | rfl
        · exact (hK.1 x hxm).1
        · exact (hK.1 x hxm).2
      exact ⟨hG _ hm, (hΨ.continuousOn _ hm).continuousAt ((isOpen_annulus p a b).mem_nhds hm)⟩
    · intro y hym x hxv
      have hm : (x : ℂ) + y * I ∈ annulus p a b := by
        rcases hxv with rfl | rfl
        · exact (hK.2 y hym).1
        · exact (hK.2 y hym).2
      exact ⟨hG _ hm, (hΨ.continuousOn _ hm).continuousAt ((isOpen_annulus p a b).mem_nhds hm)⟩
  have hsplit := rectBdry_sub_mul hΦ.continuousOn hinvc hK κ
  rw [hzero] at hsplit
  have hwind : rectBdry (fun W : ℂ => (W - p)⁻¹) x₀ x₁ y₀ y₁ = 2 * Real.pi * I := by
    have := FayBaseTate.rect_boundary_inv_sub x₀ x₁ y₀ y₁ p (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [one_div, smul_eq_mul] at this
    exact this
  rw [hwind] at hsplit
  rw [hκ] at hsplit
  field_simp at hsplit
  linear_combination -hsplit

/-! ### Changes of variables in circle integrals -/

/-- `W = p + ε z`. -/
theorem circleIntegral_affine (Φ : ℂ → ℂ) (p : ℂ) (ε r : ℝ) :
    (∮ W in C(p, ε * r), Φ W) = ∮ z in C(0, r), (ε : ℂ) * Φ (p + ε * z) := by
  unfold circleIntegral
  apply integral_congr
  intro θ _
  simp only [deriv_circleMap, smul_eq_mul, circleMap, zero_add]
  push_cast
  ring_nf

/-- `z = τ / u` (orientation reversing). -/
theorem circleIntegral_inversion (Ψ : ℂ → ℂ) {τ : ℂ} (hτ : τ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (∮ u in C(0, ρ), Ψ (τ / u) * (-(τ / u ^ 2))) = -∮ z in C(0, ‖τ‖ / ρ), Ψ z := by
  set R := ‖τ‖ / ρ
  set α := arg τ
  set F : ℝ → ℂ := fun φ => deriv (circleMap 0 R) φ • Ψ (circleMap 0 R φ) with hF
  have hFper : Function.Periodic F (2 * Real.pi) := by
    intro φ
    simp only [hF, deriv_circleMap, (periodic_circleMap 0 R) φ]
  have hτe : (‖τ‖ : ℂ) * exp (α * I) = τ := norm_mul_exp_arg_mul_I τ
  have key : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • (Ψ (τ / circleMap 0 ρ θ) *
      (-(τ / circleMap 0 ρ θ ^ 2))) = -F (α - θ) := by
    intro θ
    have hc : circleMap 0 R (α - θ) = τ / circleMap 0 ρ θ := by
      simp only [circleMap, zero_add, R]
      conv_rhs => rw [← hτe]
      push_cast
      rw [show ((α : ℂ) - θ) * I = α * I - θ * I by ring, exp_sub]
      have h1 : exp (θ * I) ≠ 0 := exp_ne_zero _
      have h2 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
      field_simp
    simp only [hF, deriv_circleMap, smul_eq_mul, hc]
    have h1 : exp (θ * I) ≠ 0 := exp_ne_zero _
    have h2 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hρ.ne'
    simp only [circleMap, zero_add]
    field_simp
  unfold circleIntegral
  simp_rw [key]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left F α]
  congr 1
  have := Function.Periodic.intervalIntegral_add_eq hFper (α - 2 * Real.pi) 0
  simp only [sub_add_cancel, zero_add] at this
  rw [sub_zero]
  exact this

/-! ### Gluing primitives -/

/-- **Gluing primitives across a preconnected overlap.** -/
theorem primitive_glue {f : ℂ → ℂ} {U₁ U₂ : Set ℂ} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (hc : IsPreconnected (U₁ ∩ U₂)) (hne : (U₁ ∩ U₂).Nonempty) {F₁ F₂ : ℂ → ℂ}
    (hF₁ : ∀ W ∈ U₁, HasDerivAt F₁ (f W) W) (hF₂ : ∀ W ∈ U₂, HasDerivAt F₂ (f W) W) :
    ∃ c : ℂ, ∃ G : ℂ → ℂ, (∀ W ∈ U₁ ∪ U₂, HasDerivAt G (f W) W) ∧ (∀ W ∈ U₁, G W = F₁ W) ∧
      ∀ W ∈ U₂, G W = F₂ W + c := by
  classical
  obtain ⟨W₀, hW₀⟩ := hne
  set c := F₁ W₀ - F₂ W₀
  have hconst : ∀ W ∈ U₁ ∩ U₂, F₁ W = F₂ W + c := by
    intro W hW
    have hd : DifferentiableOn ℂ (fun W => F₁ W - F₂ W) (U₁ ∩ U₂) := fun W hW =>
      ((hF₁ W hW.1).differentiableAt.sub (hF₂ W hW.2).differentiableAt).differentiableWithinAt
    have hd0 : (U₁ ∩ U₂).EqOn (deriv fun W => F₁ W - F₂ W) 0 := by
      intro W hW
      have h : HasDerivAt (fun W => F₁ W - F₂ W) (f W - f W) W := (hF₁ W hW.1).sub (hF₂ W hW.2)
      rw [h.deriv, sub_self]; rfl
    have := (h₁.inter h₂).is_const_of_deriv_eq_zero hc hd hd0 hW hW₀
    simp only at this
    rw [show c = F₁ W₀ - F₂ W₀ from rfl, ← this]
    ring
  refine ⟨c, fun W => if W ∈ U₁ then F₁ W else F₂ W + c, ?_, ?_, ?_⟩
  · intro W hW
    by_cases hW1 : W ∈ U₁
    · refine (hF₁ W hW1).congr_of_eventuallyEq ?_
      filter_upwards [h₁.mem_nhds hW1] with W' hW'
      simp [hW']
    · have hW2 : W ∈ U₂ := hW.resolve_left hW1
      refine ((hF₂ W hW2).add_const c).congr_of_eventuallyEq ?_
      filter_upwards [h₂.mem_nhds hW2] with W' hW'
      by_cases h : W' ∈ U₁
      · simp only [h, if_true]; exact hconst W' ⟨h, hW'⟩
      · simp [h]
  · intro W hW; simp [hW]
  · intro W hW
    by_cases h : W ∈ U₁
    · simp only [h, if_true]; exact hconst W ⟨h, hW⟩
    · simp [h]

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
