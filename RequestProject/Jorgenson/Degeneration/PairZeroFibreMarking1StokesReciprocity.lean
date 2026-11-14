module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesCover

/-!
# Riemann's bilinear reciprocity on the plumbed genus-2 fibre, in planar form

A holomorphic form on the `m`-th plumbed fibre of member 1 of the (2,1) pair is, in planar
terms (`PlanarForm τ`), a pair `(f, h)`:

* `f` (the coefficient of `dW` on the torus exterior) holomorphic on `Dom`, periodic across the
  sides of the fundamental rectangle `[1/4,5/4]²`;
* `h` (the coefficient on the neck `‖τ‖ < |z| < 1`) holomorphic there;
* compatible on the overlaps: `h z = ε f(p₁ + εz)` and `h(τ/z)(-τ/z²) = ε f(p₂ + εz)`
  for `1/4 < |z| < 1`, `ε = 1/16`.

Its four periods are: `A₁` (bottom edge), `B₁` (left edge), `A₂` (the core circle) and `B₂`
(the crossing arc `p₂ + ε/2 → p₁ + ε/2` along three segments, closed by a neck path from
`z = 1/2` to `z = 2τ`).

**Main theorem** `planar_bilinear`: if `A₂(ω) = 0` then for every `η`
`A₁(ω) B₁(η) - B₁(ω) A₁(η) = B₂(ω) A₂(η)`.

The proof is the cut-surface Stokes computation: a primitive `F` of `ω` on the cut cover
(`exists_global_primitive`, from the neck primitive given by `annulus_primitive`), Cauchy's
theorem for `F η` on the fundamental rectangle minus two squares (`rectBdry_two_holes`), the
square-to-circle and inversion changes of variables, and the jump relations of `F` across the
sides of the rectangle and along the crossing arc.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric intervalIntegral
open scoped Interval

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Stokes

/-! ### Membership in the cut cover -/

/-- The open square around the first hole. -/
abbrev Sq1 : Set ℂ := orect (122 / 256) (134 / 256) (186 / 256) (198 / 256)
/-- The open square around the second hole. -/
abbrev Sq2 : Set ℂ := orect (250 / 256) (262 / 256) (186 / 256) (198 / 256)

/-- **Every point of the closed fundamental rectangle outside the two open squares lies in the
cut cover.** -/
theorem mem_Ucov_of {W : ℂ} (h1 : 1 / 4 ≤ W.re) (h2 : W.re ≤ 5 / 4) (h3 : 1 / 4 ≤ W.im)
    (h4 : W.im ≤ 5 / 4) (hq1 : W ∉ Sq1) (hq2 : W ∉ Sq2) : W ∈ Ucov := by
  simp only [Ucov, mem_union]
  rw [mem_orect] at hq1 hq2
  by_cases hb : W.im < 187 / 256
  · left; left; left; left; left; left
    rw [mem_orect]; exact ⟨by linarith, by linarith, by linarith, hb⟩
  by_cases ht : 197 / 256 < W.im
  · right
    rw [mem_orect]; exact ⟨by linarith, by linarith, ht, by linarith⟩
  push_neg at hb ht
  by_cases hx1 : W.re < 123 / 256
  · left; left; left; left; left; right
    rw [mem_orect]; exact ⟨by linarith, hx1, by linarith, by linarith⟩
  by_cases hx3 : 133 / 256 < W.re ∧ W.re < 251 / 256
  · left; left; left; right
    rw [mem_orect]; exact ⟨hx3.1, hx3.2, by linarith, by linarith⟩
  by_cases hx5 : 261 / 256 < W.re
  · left; right
    rw [mem_orect]; exact ⟨hx5, by linarith, by linarith, by linarith⟩
  exfalso
  push_neg at hx1 hx5
  by_cases hx : W.re ≤ 133 / 256
  · exact hq1 ⟨by linarith, by linarith, by linarith, by linarith⟩
  · push_neg at hx
    have hx' : 251 / 256 ≤ W.re := by
      by_contra hc; push_neg at hc; exact hx3 ⟨hx, hc⟩
    exact hq2 ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mem_Ucov_of' {x y : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 5 / 4) (h3 : 1 / 4 ≤ y)
    (h4 : y ≤ 5 / 4) (hq1 : ¬ (122 / 256 < x ∧ x < 134 / 256 ∧ 186 / 256 < y ∧ y < 198 / 256))
    (hq2 : ¬ (250 / 256 < x ∧ x < 262 / 256 ∧ 186 / 256 < y ∧ y < 198 / 256)) :
    (x : ℂ) + y * I ∈ Ucov := by
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  exact mem_Ucov_of (by rw [hre]; exact h1) (by rw [hre]; exact h2) (by rw [him]; exact h3)
    (by rw [him]; exact h4) (by rw [mem_orect, hre, him]; exact hq1)
    (by rw [mem_orect, hre, him]; exact hq2)

/-! ### FTC along segments and paths -/

/-- FTC along a straight segment `t ↦ W + tD`. -/
theorem seg_ftc {f F : ℂ → ℂ} {W D : ℂ}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (f (W + t * D)) (W + t * D))
    (hc : ContinuousOn (fun t : ℝ => f (W + t * D)) (Icc 0 1)) :
    (∫ t in (0 : ℝ)..1, D * f (W + t * D)) = F (W + D) - F W := by
  have key := integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun t : ℝ => F (W + t * D)) (f' := fun t : ℝ => D * f (W + t * D))
    (fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have h1 : HasDerivAt (fun t : ℝ => W + (t : ℂ) * D) D t := by
        simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const D).const_add W
      have := (hF t ht).scomp t h1
      simpa [mul_comm] using this)
    (by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_const.mul hc)
  simpa using key

/-- FTC along a `C¹` path. -/
theorem path_ftc {h H : ℂ → ℂ} {γ : ℝ → ℂ} {S : Set ℂ} (hγ : ContDiff ℝ 1 γ)
    (hmaps : MapsTo γ (Icc 0 1) S) (hH : ∀ z ∈ S, HasDerivAt H (h z) z)
    (hh : ContinuousOn h S) :
    (∫ t in (0 : ℝ)..1, deriv γ t * h (γ t)) = H (γ 1) - H (γ 0) := by
  have hd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    ((hγ.differentiable (by norm_num)) t).hasDerivAt
  apply integral_eq_sub_of_hasDerivAt (f := fun t => H (γ t))
  · intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have := (hH _ (hmaps ht)).comp t (hd t)
    simpa [mul_comm] using this
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hγ.continuous_deriv (by norm_num)).continuousOn.mul (hh.comp hγ.continuous.continuousOn hmaps)

/-! ### Planar holomorphic forms on the fibre -/

/-- A holomorphic form on the plumbed fibre in planar terms: the exterior coefficient `f` of
`dW`, the neck coefficient `h`, holomorphy, periodicity across the fundamental rectangle and the
two overlap compatibilities. -/
structure PlanarForm (τ : ℂ) where
  f : ℂ → ℂ
  h : ℂ → ℂ
  hf : DifferentiableOn ℂ f Dom
  hh : DifferentiableOn ℂ h (annulus 0 ‖τ‖ 1)
  per_re : ∀ y ∈ Icc (1 / 4 : ℝ) (5 / 4),
    f (((5 / 4 : ℝ) : ℂ) + y * I) = f (((1 / 4 : ℝ) : ℂ) + y * I)
  per_im : ∀ x ∈ Icc (1 / 4 : ℝ) (5 / 4),
    f (x + ((5 / 4 : ℝ) : ℂ) * I) = f (x + ((1 / 4 : ℝ) : ℂ) * I)
  comp₁ : ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖z‖ < 1 → h z = (1 / 16 : ℂ) * f (Pt1 + (1 / 16 : ℂ) * z)
  comp₂ : ∀ z : ℂ, 1 / 4 < ‖z‖ → ‖z‖ < 1 →
    h (τ / z) * (-(τ / z ^ 2)) = (1 / 16 : ℂ) * f (Pt2 + (1 / 16 : ℂ) * z)

namespace PlanarForm

variable {τ : ℂ}

/-- The A-period of the torus (bottom edge). -/
def A1 (ω : PlanarForm τ) : ℂ := ∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), ω.f (x + ((1 / 4 : ℝ) : ℂ) * I)

/-- The B-period of the torus (left edge). -/
def B1 (ω : PlanarForm τ) : ℂ :=
  I * ∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), ω.f (((1 / 4 : ℝ) : ℂ) + y * I)

/-- The core period. -/
def A2 (ω : PlanarForm τ) : ℂ := ∮ z in C(0, 1 / 2), ω.h z

/-- The corner points of the crossing arc `p₂ + ε/2 → p₁ + ε/2`. -/
def cutW : Fin 3 → ℂ :=
  ![Pt2 + 1 / 32, Pt2 + 1 / 32 + (1 / 16 : ℂ) * I, Pt1 + 1 / 32 + (1 / 16 : ℂ) * I]

/-- The directions of the crossing arc. -/
def cutD : Fin 3 → ℂ := ![(1 / 16 : ℂ) * I, -(1 / 2), -((1 / 16 : ℂ) * I)]

/-- The crossing period: the crossing arc in the exterior, closed by the neck path `γ`. -/
def B2 (ω : PlanarForm τ) (γ : ℝ → ℂ) : ℂ :=
  (∑ k, ∫ t in (0 : ℝ)..1, cutD k * ω.f (cutW k + t * cutD k)) +
    ∫ t in (0 : ℝ)..1, deriv γ t * ω.h (γ t)

end PlanarForm

open PlanarForm

/-! ### The outer rectangle: jump relations -/

theorem left_mem {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    ((1 / 4 : ℝ) : ℂ) + y * I ∈ Ucov :=
  mem_Ucov_of' le_rfl (by norm_num) hy.1 hy.2 (fun h => by linarith [h.1])
    (fun h => by linarith [h.1])

theorem right_mem {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    ((5 / 4 : ℝ) : ℂ) + y * I ∈ Ucov :=
  mem_Ucov_of' (by norm_num) le_rfl hy.1 hy.2 (fun h => by linarith [h.2.1])
    (fun h => by linarith [h.2.1])

theorem bot_mem {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    (x : ℂ) + ((1 / 4 : ℝ) : ℂ) * I ∈ Ucov :=
  mem_Ucov_of' hx.1 hx.2 le_rfl (by norm_num) (fun h => by linarith [h.2.2.1])
    (fun h => by linarith [h.2.2.1])

theorem top_mem {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    (x : ℂ) + ((5 / 4 : ℝ) : ℂ) * I ∈ Ucov :=
  mem_Ucov_of' hx.1 hx.2 (by norm_num) le_rfl (fun h => by linarith [h.2.2.2])
    (fun h => by linarith [h.2.2.2])

theorem uIcc_sub {a : ℝ} (ha : a ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    [[(1 / 4 : ℝ), a]] ⊆ Icc (1 / 4 : ℝ) (5 / 4) := by
  rw [uIcc_of_le ha.1]; exact Icc_subset_Icc le_rfl ha.2

theorem uIcc_full : [[(1 / 4 : ℝ), 5 / 4]] = Icc (1 / 4 : ℝ) (5 / 4) := uIcc_of_le (by norm_num)

section Jumps

variable {τ : ℂ} (ω : PlanarForm τ) {F : ℂ → ℂ} (hF : ∀ W ∈ Ucov, HasDerivAt F (ω.f W) W)

theorem cont_vert {x : ℝ} {S : Set ℝ} (hS : ∀ y ∈ S, (x : ℂ) + y * I ∈ Ucov) :
    ContinuousOn (fun y : ℝ => ω.f (x + y * I)) S :=
  continuousOn_vert (ω.hf.continuousOn.mono Ucov_subset_Dom) hS

theorem cont_horiz {y : ℝ} {S : Set ℝ} (hS : ∀ x ∈ S, (x : ℂ) + y * I ∈ Ucov) :
    ContinuousOn (fun x : ℝ => ω.f (x + y * I)) S :=
  continuousOn_horiz (ω.hf.continuousOn.mono Ucov_subset_Dom) hS

include hF

/-- **The jump of the primitive across the vertical sides is the A-period.** -/
theorem jump_re {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    F (((5 / 4 : ℝ) : ℂ) + y * I) = F (((1 / 4 : ℝ) : ℂ) + y * I) + ω.A1 := by
  have hR := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := y) (x := 5 / 4)
    (fun t ht => hF _ (right_mem (uIcc_sub hy ht)))
    (cont_vert ω fun t ht => right_mem (uIcc_sub hy ht))
  have hL := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := y) (x := 1 / 4)
    (fun t ht => hF _ (left_mem (uIcc_sub hy ht)))
    (cont_vert ω fun t ht => left_mem (uIcc_sub hy ht))
  have hB := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := 5 / 4) (y := 1 / 4)
    (fun t ht => hF _ (bot_mem (uIcc_full ▸ ht)))
    (cont_horiz ω fun t ht => bot_mem (uIcc_full ▸ ht))
  have heq : (∫ t : ℝ in (1 / 4 : ℝ)..y, ω.f (((5 / 4 : ℝ) : ℂ) + t * I)) =
      ∫ t : ℝ in (1 / 4 : ℝ)..y, ω.f (((1 / 4 : ℝ) : ℂ) + t * I) :=
    integral_congr fun t ht => ω.per_re t (uIcc_sub hy ht)
  rw [heq] at hR
  unfold A1
  rw [hB]
  linear_combination hL - hR

/-- **The jump of the primitive across the horizontal sides is the B-period.** -/
theorem jump_im {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) (5 / 4)) :
    F (x + ((5 / 4 : ℝ) : ℂ) * I) = F (x + ((1 / 4 : ℝ) : ℂ) * I) + ω.B1 := by
  have hT := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := x) (y := 5 / 4)
    (fun t ht => hF _ (top_mem (uIcc_sub hx ht)))
    (cont_horiz ω fun t ht => top_mem (uIcc_sub hx ht))
  have hB := horiz_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := x) (y := 1 / 4)
    (fun t ht => hF _ (bot_mem (uIcc_sub hx ht)))
    (cont_horiz ω fun t ht => bot_mem (uIcc_sub hx ht))
  have hL := vert_ftc (G := F) (Φ := ω.f) (a := 1 / 4) (b := 5 / 4) (x := 1 / 4)
    (fun t ht => hF _ (left_mem (uIcc_full ▸ ht)))
    (cont_vert ω fun t ht => left_mem (uIcc_full ▸ ht))
  have heq : (∫ t : ℝ in (1 / 4 : ℝ)..x, ω.f (t + ((5 / 4 : ℝ) : ℂ) * I)) =
      ∫ t : ℝ in (1 / 4 : ℝ)..x, ω.f (t + ((1 / 4 : ℝ) : ℂ) * I) :=
    integral_congr fun t ht => ω.per_im t (uIcc_sub hx ht)
  rw [heq] at hT
  unfold B1
  rw [hL]
  linear_combination hB - hT

end Jumps

/-- **The outer boundary integral of `F η`** is `A₁(ω) B₁(η) - B₁(ω) A₁(η)`. -/
theorem rectBdry_outer {τ : ℂ} (ω η : PlanarForm τ) {F : ℂ → ℂ}
    (hF : ∀ W ∈ Ucov, HasDerivAt F (ω.f W) W) :
    rectBdry (fun W => F W * η.f W) (1 / 4) (5 / 4) (1 / 4) (5 / 4) =
      ω.A1 * η.B1 - ω.B1 * η.A1 := by
  have hFc : ContinuousOn F Ucov := fun W hW => (hF W hW).continuousAt.continuousWithinAt
  have hgc : ContinuousOn η.f Ucov := η.hf.continuousOn.mono Ucov_subset_Dom
  have hFg : ContinuousOn (fun W => F W * η.f W) Ucov := hFc.mul hgc
  -- integrability along the bottom and the left edge
  have iFb : IntervalIntegrable (fun x : ℝ => F (x + ((1 / 4 : ℝ) : ℂ) * I) *
      η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hFg fun x hx => bot_mem (uIcc_full ▸ hx)).intervalIntegrable
  have igb : IntervalIntegrable (fun x : ℝ => η.f (x + ((1 / 4 : ℝ) : ℂ) * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_horiz hgc fun x hx => bot_mem (uIcc_full ▸ hx)).intervalIntegrable
  have iFl : IntervalIntegrable (fun y : ℝ => F (((1 / 4 : ℝ) : ℂ) + y * I) *
      η.f (((1 / 4 : ℝ) : ℂ) + y * I)) MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hFg fun y hy => left_mem (uIcc_full ▸ hy)).intervalIntegrable
  have igl : IntervalIntegrable (fun y : ℝ => η.f (((1 / 4 : ℝ) : ℂ) + y * I))
      MeasureTheory.volume (1 / 4) (5 / 4) :=
    (continuousOn_vert hgc fun y hy => left_mem (uIcc_full ▸ hy)).intervalIntegrable
  have hT : (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), F (x + ((5 / 4 : ℝ) : ℂ) * I) *
      η.f (x + ((5 / 4 : ℝ) : ℂ) * I)) =
      (∫ x : ℝ in (1 / 4 : ℝ)..(5 / 4), F (x + ((1 / 4 : ℝ) : ℂ) * I) *
        η.f (x + ((1 / 4 : ℝ) : ℂ) * I)) + ω.B1 * η.A1 := by
    rw [A1, ← intervalIntegral.integral_const_mul, ← integral_add iFb (igb.const_mul _)]
    refine integral_congr fun x hx => ?_
    have hx' := uIcc_full ▸ hx
    rw [jump_im ω hF hx', η.per_im x hx']
    ring
  have hR : (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), F (((5 / 4 : ℝ) : ℂ) + y * I) *
      η.f (((5 / 4 : ℝ) : ℂ) + y * I)) =
      (∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), F (((1 / 4 : ℝ) : ℂ) + y * I) *
        η.f (((1 / 4 : ℝ) : ℂ) + y * I)) +
        ω.A1 * ∫ y : ℝ in (1 / 4 : ℝ)..(5 / 4), η.f (((1 / 4 : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_const_mul, ← integral_add iFl (igl.const_mul _)]
    refine integral_congr fun y hy => ?_
    have hy' := uIcc_full ▸ hy
    rw [jump_re ω hF hy', η.per_re y hy']
    ring
  unfold rectBdry
  rw [hT, hR]
  simp only [B1]
  ring

/-! ### The two holes -/

theorem holeRegion1_subset :
    holeRegion (1 / 4) (3 / 4) (1 / 4) (5 / 4) (122 / 256) (134 / 256) (186 / 256) (198 / 256) ⊆
      Ucov := by
  intro W hW
  obtain ⟨h1, h2⟩ := hW
  rw [mem_reProdIm] at h1
  exact mem_Ucov_of h1.1.1 (by linarith [h1.1.2]) h1.2.1 h1.2.2 h2
    (fun h => by rw [mem_orect] at h; linarith [h.1, h1.1.2])

theorem holeRegion2_subset :
    holeRegion (3 / 4) (5 / 4) (1 / 4) (5 / 4) (250 / 256) (262 / 256) (186 / 256) (198 / 256) ⊆
      Ucov := by
  intro W hW
  obtain ⟨h1, h2⟩ := hW
  rw [mem_reProdIm] at h1
  exact mem_Ucov_of (by linarith [h1.1.1]) h1.1.2 h1.2.1 h1.2.2
    (fun h => by rw [mem_orect] at h; linarith [h.2.1, h1.1.1]) h2

/-- Cauchy on the fundamental rectangle minus the two squares. -/
theorem rectBdry_outer_eq_holes {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ Ucov) :
    rectBdry Φ (1 / 4) (5 / 4) (1 / 4) (5 / 4) =
      rectBdry Φ (122 / 256) (134 / 256) (186 / 256) (198 / 256) +
        rectBdry Φ (250 / 256) (262 / 256) (186 / 256) (198 / 256) :=
  rectBdry_two_holes (c := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (hΦ.mono holeRegion1_subset) (hΦ.mono holeRegion2_subset)

theorem sq_norm_lt {p : ℂ} {x y : ℝ} (hx : |x - p.re| ≤ 6 / 256) (hy : |y - p.im| ≤ 6 / 256) :
    ‖(x : ℂ) + y * I - p‖ < 1 / 16 := by
  refine (norm_sub_le_re_im _ p).trans_lt ?_
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  linarith

theorem rectBdry_sq1 {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ An1) :
    rectBdry Φ (122 / 256) (134 / 256) (186 / 256) (198 / 256) = ∮ z in C(Pt1, 1 / 32), Φ z := by
  apply rectBdry_eq_circleIntegral (a := 1 / 64) (b := 1 / 16) (by norm_num) (by norm_num)
    (by norm_num) hΦ <;> try (simp only [Pt1_re, Pt1_im]; norm_num)
  intro x hx y hy
  apply sq_norm_lt <;> rw [abs_le] <;> simp only [Pt1_re, Pt1_im] <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem rectBdry_sq2 {Φ : ℂ → ℂ} (hΦ : DifferentiableOn ℂ Φ An2) :
    rectBdry Φ (250 / 256) (262 / 256) (186 / 256) (198 / 256) = ∮ z in C(Pt2, 1 / 32), Φ z := by
  apply rectBdry_eq_circleIntegral (a := 1 / 64) (b := 1 / 16) (by norm_num) (by norm_num)
    (by norm_num) hΦ <;> try (simp only [Pt2_re, Pt2_im]; norm_num)
  intro x hx y hy
  apply sq_norm_lt <;> rw [abs_le] <;> simp only [Pt2_re, Pt2_im] <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-! ### The neck -/

section Neck

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16)

/-- The neck annulus. -/
abbrev NA (τ : ℂ) : Set ℂ := annulus 0 ‖τ‖ 1

include hτ in
theorem mem_NA_of {z : ℂ} (h1 : 1 / 4 < ‖z‖) (h2 : ‖z‖ < 1) : z ∈ NA τ := by
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero] <;> linarith

include hτ0 hτ in
theorem inv_mem_NA {z : ℂ} (h1 : 1 / 4 < ‖z‖) (h2 : ‖z‖ < 1) : τ / z ∈ NA τ := by
  have hz : 0 < ‖z‖ := by linarith
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero, norm_div]
  · rw [lt_div_iff₀ hz]; nlinarith
  · rw [div_lt_iff₀ hz]; nlinarith

theorem norm_sixteen_sub {W p : ℂ} : ‖16 * (W - p)‖ = 16 * ‖W - p‖ := by
  rw [norm_mul]; norm_num

include hτ in
/-- The primitive `H((W - p₁)/ε)` on the first overlap annulus. -/
theorem hasDerivAt_H₁ (ω : PlanarForm τ) {H : ℂ → ℂ} (hH : ∀ z ∈ NA τ, HasDerivAt H (ω.h z) z)
    {W : ℂ} (hW : W ∈ An1) : HasDerivAt (fun W => H (16 * (W - Pt1))) (ω.f W) W := by
  have hn := norm_sixteen_sub (W := W) (p := Pt1)
  have h1 : 1 / 4 < ‖16 * (W - Pt1)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt1)‖ < 1 := by rw [hn]; linarith [hW.2]
  have hd : HasDerivAt (fun W => 16 * (W - Pt1)) 16 W := by
    simpa using ((hasDerivAt_id W).sub_const Pt1).const_mul (16 : ℂ)
  have := (hH _ (mem_NA_of hτ h1 h2)).comp W hd
  convert this using 1
  rw [ω.comp₁ _ h1 h2]
  rw [show Pt1 + (1 / 16 : ℂ) * (16 * (W - Pt1)) = W by ring]
  ring

include hτ0 hτ in
/-- The primitive `H(τ / ((W - p₂)/ε))` on the second overlap annulus. -/
theorem hasDerivAt_H₂ (ω : PlanarForm τ) {H : ℂ → ℂ} (hH : ∀ z ∈ NA τ, HasDerivAt H (ω.h z) z)
    {W : ℂ} (hW : W ∈ An2) : HasDerivAt (fun W => H (τ / (16 * (W - Pt2)))) (ω.f W) W := by
  have hn := norm_sixteen_sub (W := W) (p := Pt2)
  have h1 : 1 / 4 < ‖16 * (W - Pt2)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt2)‖ < 1 := by rw [hn]; linarith [hW.2]
  have hz : 16 * (W - Pt2) ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have hd : HasDerivAt (fun W => τ / (16 * (W - Pt2))) (-(τ / (16 * (W - Pt2)) ^ 2) * 16) W := by
    have h3 : HasDerivAt (fun W => 16 * (W - Pt2)) 16 W := by
      simpa using ((hasDerivAt_id W).sub_const Pt2).const_mul (16 : ℂ)
    have := (h3.inv hz).const_mul τ
    convert this using 1
    field_simp
  have := (hH _ (inv_mem_NA hτ0 hτ h1 h2)).comp W hd
  convert this using 1
  rw [← mul_assoc, ω.comp₂ _ h1 h2]
  rw [show Pt2 + (1 / 16 : ℂ) * (16 * (W - Pt2)) = W by ring]
  ring

end Neck

section Circles

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16)

include hτ0 hτ in
theorem sphere_subset_NA {R : ℝ} (h1 : 2 * ‖τ‖ ≤ R) (h2 : R ≤ 1 / 2) : sphere (0 : ℂ) R ⊆ NA τ := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  intro z hz
  rw [mem_sphere, dist_zero_right] at hz
  refine ⟨?_, ?_⟩ <;> simp only [sub_zero, hz] <;> linarith

include hτ0 hτ in
/-- Annulus invariance between the radii `2‖τ‖` and `1/2` in the neck. -/
theorem circle_NA_invariance {Ψ : ℂ → ℂ} (hΨ : DifferentiableOn ℂ Ψ (NA τ)) :
    (∮ z in C(0, 1 / 2), Ψ z) = ∮ z in C(0, 2 * ‖τ‖), Ψ z := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have hsub : closedBall (0 : ℂ) (1 / 2) \ ball 0 (2 * ‖τ‖) ⊆ NA τ := by
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    rw [mem_closedBall, dist_zero_right] at h1
    rw [mem_ball, dist_zero_right, not_lt] at h2
    refine ⟨?_, ?_⟩ <;> simp only [sub_zero] <;> linarith
  apply circleIntegral_eq_of_differentiable_on_annulus_off_countable (by positivity)
    (by linarith) countable_empty (hΨ.continuousOn.mono hsub)
  intro z hz
  have hz' : z ∈ NA τ := hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
  exact (hΨ z hz').differentiableAt ((isOpen_annulus 0 ‖τ‖ 1).mem_nhds hz')

theorem circle_split {Ψ₁ Ψ₂ : ℂ → ℂ} {R : ℝ} (hR : 0 ≤ R) (h₁ : ContinuousOn Ψ₁ (sphere 0 R))
    (h₂ : ContinuousOn Ψ₂ (sphere 0 R)) (c : ℂ) :
    (∮ z in C(0, R), (Ψ₁ z + c) * Ψ₂ z) = (∮ z in C(0, R), Ψ₁ z * Ψ₂ z) + c * ∮ z in C(0, R), Ψ₂ z := by
  have e : (fun z => (Ψ₁ z + c) * Ψ₂ z) = fun z => Ψ₁ z * Ψ₂ z + c * Ψ₂ z := by
    funext z; ring
  rw [e, circleIntegral.integral_add (f := fun z => Ψ₁ z * Ψ₂ z) (g := fun z => c * Ψ₂ z)
    ((h₁.mul h₂).circleIntegrable hR) ((continuousOn_const.mul h₂).circleIntegrable hR),
    circleIntegral.integral_const_mul]

end Circles

section Main

variable {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω η : PlanarForm τ)

/-- The first hole: the circle around `p₁` becomes the neck circle `|z| = 1/2`. -/
theorem circle_hole1 {H F : ℂ → ℂ} {c₁ : ℂ} (hF1 : ∀ W ∈ An1, F W = H (16 * (W - Pt1)) + c₁) :
    (∮ z in C(Pt1, 1 / 32), F z * η.f z) = ∮ z in C(0, 1 / 2), (H z + c₁) * η.h z := by
  rw [show (1 / 32 : ℝ) = 1 / 16 * (1 / 2) by norm_num, circleIntegral_affine]
  apply circleIntegral.integral_congr (by norm_num)
  intro z hz
  have hzn : ‖z‖ = 1 / 2 := by simpa using hz
  have hW : Pt1 + ((1 / 16 : ℝ) : ℂ) * z ∈ An1 := by
    have : ‖Pt1 + ((1 / 16 : ℝ) : ℂ) * z - Pt1‖ = 1 / 32 := by
      rw [add_sub_cancel_left, norm_mul, hzn]; norm_num
    exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
  simp only
  rw [hF1 _ hW, η.comp₁ z (by rw [hzn]; norm_num) (by rw [hzn]; norm_num)]
  push_cast
  rw [show (16 : ℂ) * (Pt1 + 1 / 16 * z - Pt1) = z by ring]
  ring

include hτ0 in
/-- The second hole: the circle around `p₂` becomes the reversed neck circle `|z| = 2‖τ‖`. -/
theorem circle_hole2 {H F : ℂ → ℂ} {c₂ : ℂ}
    (hF2 : ∀ W ∈ An2, F W = H (τ / (16 * (W - Pt2))) + c₂) :
    (∮ z in C(Pt2, 1 / 32), F z * η.f z) = -∮ z in C(0, 2 * ‖τ‖), (H z + c₂) * η.h z := by
  rw [show (1 / 32 : ℝ) = 1 / 16 * (1 / 2) by norm_num, circleIntegral_affine]
  rw [show 2 * ‖τ‖ = ‖τ‖ / (1 / 2) by ring]
  rw [← circleIntegral_inversion (fun w => (H w + c₂) * η.h w) hτ0 (by norm_num : (0 : ℝ) < 1 / 2)]
  apply circleIntegral.integral_congr (by norm_num)
  intro z hz
  have hzn : ‖z‖ = 1 / 2 := by simpa using hz
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; norm_num at hzn
  have hW : Pt2 + ((1 / 16 : ℝ) : ℂ) * z ∈ An2 := by
    have : ‖Pt2 + ((1 / 16 : ℝ) : ℂ) * z - Pt2‖ = 1 / 32 := by
      rw [add_sub_cancel_left, norm_mul, hzn]; norm_num
    exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
  simp only
  rw [hF2 _ hW]
  have hc := η.comp₂ z (by rw [hzn]; norm_num) (by rw [hzn]; norm_num)
  push_cast at hc ⊢
  rw [show (16 : ℂ) * (Pt2 + 1 / 16 * z - Pt2) = z by ring, mul_assoc, hc]
  ring

end Main

section CrossingArc

theorem cut_re0 (t : ℝ) : (cutW 0 + t * cutD 0).re = 1 + 1 / 32 := by
  simp [cutW, cutD]
theorem cut_im0 (t : ℝ) : (cutW 0 + t * cutD 0).im = 3 / 4 + t / 16 := by
  (simp [cutW, cutD]; ring)
theorem cut_re1 (t : ℝ) : (cutW 1 + t * cutD 1).re = 1 + 1 / 32 - t / 2 := by
  (simp [cutW, cutD]; ring)
theorem cut_im1 (t : ℝ) : (cutW 1 + t * cutD 1).im = 3 / 4 + 1 / 16 := by
  simp [cutW, cutD]
theorem cut_re2 (t : ℝ) : (cutW 2 + t * cutD 2).re = 1 / 2 + 1 / 32 := by
  simp [cutW, cutD]
theorem cut_im2 (t : ℝ) : (cutW 2 + t * cutD 2).im = 3 / 4 + 1 / 16 - t / 16 := by
  (simp [cutW, cutD]; ring)

theorem cut_mem0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutW 0 + t * cutD 0 ∈ Ucov := by
  obtain ⟨t0, t1⟩ := ht
  exact mem_Ucov_of (by rw [cut_re0]; norm_num) (by rw [cut_re0]; norm_num)
    (by rw [cut_im0]; linarith) (by rw [cut_im0]; linarith)
    (fun h => by rw [mem_orect, cut_re0] at h; linarith [h.2.1])
    (fun h => by rw [mem_orect, cut_re0] at h; linarith [h.2.1])

theorem cut_mem1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutW 1 + t * cutD 1 ∈ Ucov := by
  obtain ⟨t0, t1⟩ := ht
  exact mem_Ucov_of (by rw [cut_re1]; linarith) (by rw [cut_re1]; linarith)
    (by rw [cut_im1]; norm_num) (by rw [cut_im1]; norm_num)
    (fun h => by rw [mem_orect, cut_im1] at h; linarith [h.2.2.2])
    (fun h => by rw [mem_orect, cut_im1] at h; linarith [h.2.2.2])

theorem cut_mem2 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutW 2 + t * cutD 2 ∈ Ucov := by
  obtain ⟨t0, t1⟩ := ht
  exact mem_Ucov_of (by rw [cut_re2]; norm_num) (by rw [cut_re2]; norm_num)
    (by rw [cut_im2]; linarith) (by rw [cut_im2]; linarith)
    (fun h => by rw [mem_orect, cut_re2] at h; linarith [h.1])
    (fun h => by rw [mem_orect, cut_re2] at h; linarith [h.2.1])

/-- The crossing arc lies in the cut cover. -/
theorem cut_mem (k : Fin 3) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutW k + t * cutD k ∈ Ucov := by
  fin_cases k
  · exact cut_mem0 ht
  · exact cut_mem1 ht
  · exact cut_mem2 ht

theorem cut_join0 : cutW 0 + cutD 0 = cutW 1 := by simp [cutW, cutD]
theorem cut_join1 : cutW 1 + cutD 1 = cutW 2 := by
  apply Complex.ext
  · simp [cutW, cutD]; norm_num
  · simp [cutW, cutD]
theorem cut_end : cutW 2 + cutD 2 = Pt1 + 1 / 32 := by simp [cutW, cutD]
theorem cut_start : cutW 0 = Pt2 + 1 / 32 := by simp [cutW]

/-- **The crossing arc integral is the difference of the primitive at the two cut points.** -/
theorem crossing_ftc {τ : ℂ} (ω : PlanarForm τ) {F : ℂ → ℂ}
    (hF : ∀ W ∈ Ucov, HasDerivAt F (ω.f W) W) :
    (∑ k, ∫ t in (0 : ℝ)..1, cutD k * ω.f (cutW k + t * cutD k)) =
      F (Pt1 + 1 / 32) - F (Pt2 + 1 / 32) := by
  have hk : ∀ k : Fin 3, (∫ t in (0 : ℝ)..1, cutD k * ω.f (cutW k + t * cutD k)) =
      F (cutW k + cutD k) - F (cutW k) := by
    intro k
    apply seg_ftc
    · intro t ht; exact hF _ (cut_mem k ht)
    · exact ω.hf.continuousOn.comp (by fun_prop) fun t ht => Ucov_subset_Dom (cut_mem k ht)
  rw [Fin.sum_univ_three, hk, hk, hk, cut_join0, cut_join1, cut_end, cut_start]
  ring

end CrossingArc

/-! ### The bilinear reciprocity -/

/-- **Riemann's bilinear reciprocity on the plumbed genus-2 fibre (planar form).** For planar
forms `ω`, `η` on the fibre with parameter `τ`, if the core period of `ω` vanishes then
`A₁(ω) B₁(η) - B₁(ω) A₁(η) = B₂(ω) A₂(η)`, where `B₂` closes the crossing arc by any `C¹`
neck path `γ` from `z = 1/2` to `z = 2τ`. -/
theorem planar_bilinear {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω η : PlanarForm τ)
    (hA : ω.A2 = 0) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hγ0 : γ 0 = 1 / 2) (hγ1 : γ 1 = 2 * τ)
    (hγm : MapsTo γ (Icc 0 1) (NA τ)) :
    ω.A1 * η.B1 - ω.B1 * η.A1 = ω.B2 γ * η.A2 := by
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  -- the neck primitive
  obtain ⟨H, hH⟩ := annulus_primitive (p := 0) (a := ‖τ‖) (b := 1) (r := 1 / 2) ht
    (by linarith) (by norm_num) ω.hh hA
  -- the global primitive on the cut cover
  obtain ⟨F, c₁, c₂, hF, hF1, hF2⟩ := exists_global_primitive ω.hf
    (H₁ := fun W => H (16 * (W - Pt1))) (H₂ := fun W => H (τ / (16 * (W - Pt2))))
    (fun W hW => hasDerivAt_H₁ hτ ω hH hW) (fun W hW => hasDerivAt_H₂ hτ0 hτ ω hH hW)
  -- Cauchy on the rectangle minus two squares
  have hΦ : DifferentiableOn ℂ (fun W => F W * η.f W) Ucov := fun W hW =>
    ((hF W hW).differentiableAt.mul
      ((η.hf W (Ucov_subset_Dom hW)).differentiableAt
        (isOpen_Dom.mem_nhds (Ucov_subset_Dom hW)))).differentiableWithinAt
  have hAn1 : An1 ⊆ Ucov := fun W hW => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hW))))
  have hAn2 : An2 ⊆ Ucov := fun W hW => Or.inl (Or.inl (Or.inr hW))
  have hmain := rectBdry_outer_eq_holes hΦ
  rw [rectBdry_outer ω η hF, rectBdry_sq1 (hΦ.mono hAn1), rectBdry_sq2 (hΦ.mono hAn2),
    circle_hole1 η hF1, circle_hole2 hτ0 η hF2] at hmain
  -- the neck circles
  have hHd : DifferentiableOn ℂ H (NA τ) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have hs1 := sphere_subset_NA hτ0 hτ (R := 1 / 2) (by linarith) le_rfl
  have hs2 := sphere_subset_NA hτ0 hτ (R := 2 * ‖τ‖) le_rfl (by linarith)
  rw [circle_split (by norm_num) (hHd.continuousOn.mono hs1) (η.hh.continuousOn.mono hs1),
    circle_split (by positivity) (hHd.continuousOn.mono hs2) (η.hh.continuousOn.mono hs2),
    circle_NA_invariance hτ0 hτ (Ψ := fun z => H z * η.h z) (hHd.mul η.hh),
    circle_NA_invariance hτ0 hτ η.hh] at hmain
  -- the crossing period
  have hB2 : ω.B2 γ = c₁ - c₂ := by
    unfold B2
    rw [crossing_ftc ω hF, path_ftc hγ hγm hH ω.hh.continuousOn, hγ0, hγ1]
    have m1 : Pt1 + 1 / 32 ∈ An1 := by
      have : ‖Pt1 + 1 / 32 - Pt1‖ = 1 / 32 := by rw [add_sub_cancel_left]; norm_num
      exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
    have m2 : Pt2 + 1 / 32 ∈ An2 := by
      have : ‖Pt2 + 1 / 32 - Pt2‖ = 1 / 32 := by rw [add_sub_cancel_left]; norm_num
      exact ⟨by rw [this]; norm_num, by rw [this]; norm_num⟩
    rw [hF1 _ m1, hF2 _ m2, add_sub_cancel_left, add_sub_cancel_left]
    rw [show (16 : ℂ) * (1 / 32) = 1 / 2 by norm_num, show τ / (1 / 2) = 2 * τ by
      field_simp]
    ring
  have hA2 : η.A2 = ∮ z in C(0, 2 * ‖τ‖), η.h z := circle_NA_invariance hτ0 hτ η.hh
  rw [hB2, hA2]
  linear_combination hmain

end ArithCoh.Jorgenson.Degeneration.PairZero.Stokes
