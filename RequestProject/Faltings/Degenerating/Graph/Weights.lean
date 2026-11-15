import RequestProject.Faltings.Degenerating.Graph.Projection

/-!
# Faltings (2021), p.77: the edge weights `w_e`

`w_e := (P_s 1_e)_e`, the `e`-coordinate of the `s`-orthogonal projection of
the unit vector `1_e` onto `X = H₁(Γ,ℝ)`.  We prove

* `s_e w_e = ⟨P1_e, P1_e⟩_s` and `s_e (1 - w_e) = ⟨1_e - P1_e, 1_e - P1_e⟩_s`,
  hence `0 ≤ w_e ≤ 1`;
* the paper's description (p.77): `w_e / s_e` is the squared `s`-dual norm of
  the linear form `x ↦ x_e` on `X` (`weight_dual_norm`), i.e. `s_e w_e` is the
  squared dual norm of `x ↦ s_e x_e`;
* degree-0 homogeneity in `s`;
* loops have `w_e = 1`;
* `w_e = 0` iff `e` is a bridge.

Foster's identity `Σ w_e = rank X` is in `Graph/Rank.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- The Arakelov edge weight `w_e` (Faltings 2021, p.77). -/
def weight (s : E → ℝ) (e : E) : ℝ := Γ.proj s (Pi.single e 1) e

variable {Γ} {s : E → ℝ}

theorem sInner_single_left (x : E → ℝ) (e : E) :
    sInner s (Pi.single e 1) x = s e * x e := by
  unfold sInner
  rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem sInner_comm (x y : E → ℝ) : sInner s x y = sInner s y x := by
  unfold sInner; exact Finset.sum_congr rfl fun e _ => by ring

/-- `s_e w_e = ‖P 1_e‖²_s`. -/
theorem sInner_proj_single (hs : ∀ e, 0 < s e) (e : E) :
    sInner s (Γ.proj s (Pi.single e 1)) (Γ.proj s (Pi.single e 1)) = s e * Γ.weight s e := by
  rw [sInner_proj_proj hs, sInner_single_left]; rfl

/-- `s_e (1 - w_e) = ‖1_e - P 1_e‖²_s`, the squared `s`-norm of the projection of
`1_e` to `X^⊥`. -/
theorem sInner_perp_single (hs : ∀ e, 0 < s e) (e : E) :
    sInner s (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a)
      (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a) =
      s e * (1 - Γ.weight s e) := by
  have h := proj_orth (Γ := Γ) hs (Pi.single e 1) _ (proj_mem hs (Pi.single e 1))
  have h2 : sInner s (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a)
      (Pi.single e 1) = s e * (1 - Γ.weight s e) := by
    rw [sInner_comm, sInner_single_left]; simp [weight]
  rw [← h2, ← sub_zero (sInner s _ (Pi.single e 1)), ← h]
  unfold sInner
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem weight_nonneg (hs : ∀ e, 0 < s e) (e : E) : 0 ≤ Γ.weight s e := by
  have h := sInner_self_nonneg hs (Γ.proj s (Pi.single e 1))
  rw [sInner_proj_single hs] at h
  exact (mul_nonneg_iff_of_pos_left (hs e)).mp h

theorem weight_le_one (hs : ∀ e, 0 < s e) (e : E) : Γ.weight s e ≤ 1 := by
  have h := sInner_self_nonneg hs
    (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a)
  rw [sInner_perp_single hs] at h
  have := (mul_nonneg_iff_of_pos_left (hs e)).mp h
  linarith

/-- `w_e = 0` iff every cycle vanishes on `e`. -/
theorem weight_eq_zero_iff_cycles (hs : ∀ e, 0 < s e) (e : E) :
    Γ.weight s e = 0 ↔ ∀ z ∈ Γ.cycles, z e = 0 := by
  constructor
  · intro hw z hz
    have hp : Γ.proj s (Pi.single e 1) = 0 := by
      apply eq_zero_of_sInner_self hs
      rw [sInner_proj_single hs, hw, mul_zero]
    have h := proj_orth (Γ := Γ) hs (Pi.single e 1) z hz
    rw [hp] at h
    simp only [Pi.zero_apply, sub_zero] at h
    have : sInner s (Pi.single e 1) z = 0 := h
    rw [sInner_single_left] at this
    exact (mul_eq_zero.mp this).resolve_left (hs e).ne'
  · intro h
    exact h (Γ.proj s (Pi.single e 1)) (proj_mem hs _)

/-- The paper's form (p.77): `w_e / s_e` is the squared `s`-dual norm of
`x ↦ x_e` on `X`: `s_e x_e² ≤ w_e ⟨x,x⟩_s` on `X`, with equality at `x = P1_e`. -/
theorem weight_dual_norm (hs : ∀ e, 0 < s e) (e : E) :
    (∀ x ∈ Γ.cycles, s e * x e ^ 2 ≤ Γ.weight s e * sInner s x x) ∧
    s e * (Γ.proj s (Pi.single e 1) e) ^ 2 =
      Γ.weight s e * sInner s (Γ.proj s (Pi.single e 1)) (Γ.proj s (Pi.single e 1)) := by
  have hpp := sInner_proj_single (Γ := Γ) hs e
  refine ⟨fun x hx => ?_, ?_⟩
  swap
  · rw [hpp]; change s e * (Γ.weight s e) ^ 2 = _; ring
  -- `s_e x_e = ⟨p, x⟩_s`
  have hrep : s e * x e = sInner s (Γ.proj s (Pi.single e 1)) x := by
    have h := proj_orth (Γ := Γ) hs (Pi.single e 1) x hx
    rw [← sInner_single_left]
    unfold sInner at h ⊢
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    exact Finset.sum_congr rfl fun a _ => by ring
  -- Cauchy–Schwarz via `⟨t p - x, t p - x⟩_s ≥ 0`
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * (s e * Γ.weight s e) - 2 * t * (s e * x e) + sInner s x x := by
    intro t
    have h0 := sInner_self_nonneg hs (fun a => t * Γ.proj s (Pi.single e 1) a - x a)
    have hexp : sInner s (fun a => t * Γ.proj s (Pi.single e 1) a - x a) (fun a => t * Γ.proj s (Pi.single e 1) a - x a) =
        t ^ 2 * sInner s (Γ.proj s (Pi.single e 1)) (Γ.proj s (Pi.single e 1)) - 2 * t * sInner s (Γ.proj s (Pi.single e 1)) x + sInner s x x := by
      unfold sInner
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hexp, hpp, ← hrep] at h0
    exact h0
  have hw0 := weight_nonneg (Γ := Γ) hs e
  have hse := hs e
  rcases hw0.lt_or_eq with hwpos | hw
  · have h := hq (x e / Γ.weight s e)
    have h2 : (x e / Γ.weight s e) ^ 2 * (s e * Γ.weight s e) -
        2 * (x e / Γ.weight s e) * (s e * x e) = -(s e * x e ^ 2) / Γ.weight s e := by
      field_simp; ring
    rw [h2] at h
    have h3 : s e * x e ^ 2 / Γ.weight s e ≤ sInner s x x := by
      have : -(s e * x e ^ 2) / Γ.weight s e = -(s e * x e ^ 2 / Γ.weight s e) := by ring
      linarith
    rw [div_le_iff₀ hwpos] at h3
    linarith
  · have hx0 := (weight_eq_zero_iff_cycles (Γ := Γ) hs e).mp hw.symm x hx
    rw [hx0, ← hw]; simp

/-- Degree-0 homogeneity of the weights. -/
theorem weight_scale (hs : ∀ e, 0 < s e) {c : ℝ} (hc : 0 < c) (e : E) :
    Γ.weight (fun a => c * s a) e = Γ.weight s e := by
  simp only [weight, proj_scale hs hc]

/-- A loop has weight `1`. -/
theorem weight_loop (hs : ∀ e, 0 < s e) {e : E} (he : Γ.src e = Γ.dst e) :
    Γ.weight s e = 1 := by
  have hmem : (Pi.single e (1:ℝ) : E → ℝ) ∈ Γ.cycles := by
    rw [mem_cycles]; intro v
    have := edgeUnitFlow_divergence Γ.src Γ.dst e v
    have hu : (edgeUnitFlow e : E → ℝ) = Pi.single e 1 := by
      funext a; simp [edgeUnitFlow, Pi.single_apply]
    rw [← hu, this, he, sub_self]
  simp [weight, proj_of_mem hs hmem]

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
