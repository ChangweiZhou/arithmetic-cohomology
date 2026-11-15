import RequestProject.Faltings.Degenerating.Graph.Projection

/-!
# Faltings (2021), Corollary 3 and the Remark after it (pp.74–75)

Norms on `ℝ^E` are the sup norm (any fixed norm works up to constants
depending only on `|E|`).  General form (`cor3_general`): if
`σ ≤ s_e` for all `e`, `|b(x,x')| ≤ β‖x‖‖x'‖` and `|λ(x)| ≤ β‖x‖` on `X`
with `0 ≤ β < σ`, then for every `y ∈ ℝ^E` there is a unique `y' ∈ X` with
`⟨x,y'⟩_s + b(x,y') = ⟨x,y⟩_s + λ(x)` for all `x ∈ X`, and
`‖y' - P_s y‖ ≤ β (1 + ‖P_s y‖)/(σ - β)` with `‖P_s y‖ ≤ 2|E|‖y‖` (Lemma 2).

* Corollary 3: `σ = 2`, `β = 1` gives `‖y'‖ ≤ 1 + 4|E|‖y‖`, independent of
  `s`, `b`, `λ`.
* Remark: `σ = 2c`, `β = c` gives the same bound; and with `β = 1`,
  `σ = 2c` (`c ≥ 1`), `‖y' - P_s y‖ ≤ (1 + 2|E|‖y‖)/(2c - 1)`, so `y'` tends
  to the `s`-orthogonal projection at rate `O(c⁻¹)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable {Γ : GenusGraph V E} {s : E → ℝ}

/-- `⟨·,·⟩_s` as a bilinear form. -/
def sBil (s : E → ℝ) : LinearMap.BilinForm ℝ (E → ℝ) :=
  LinearMap.mk₂ ℝ (sInner s)
    (fun x x' y => by simp only [sInner, Pi.add_apply, ← Finset.sum_add_distrib]; congr; ext; ring)
    (fun c x y => by simp only [sInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr; ext; ring)
    (fun x y y' => by simp only [sInner, Pi.add_apply, ← Finset.sum_add_distrib]; congr; ext; ring)
    (fun c x y => by simp only [sInner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; congr; ext; ring)

theorem sBil_apply (x y : E → ℝ) : sBil s x y = sInner s x y := rfl

theorem norm_sq_le_sInner {σ : ℝ} (hσ : 0 ≤ σ) (hsσ : ∀ e, σ ≤ s e) (x : E → ℝ) :
    σ * ‖x‖ ^ 2 ≤ sInner s x x := by
  have hs0 : ∀ e, 0 ≤ s e := fun e => hσ.trans (hsσ e)
  have hterm : ∀ e, σ * x e ^ 2 ≤ sInner s x x := by
    intro e
    have h1 : s e * x e * x e ≤ sInner s x x :=
      Finset.single_le_sum (f := fun e => s e * x e * x e)
        (fun i _ => by
          show 0 ≤ s i * x i * x i
          rw [mul_assoc]; exact mul_nonneg (hs0 i) (mul_self_nonneg _))
        (Finset.mem_univ e)
    nlinarith [hsσ e, sq_nonneg (x e)]
  rcases isEmpty_or_nonempty E with hE | hE
  · have : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
    rw [this]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact Finset.sum_nonneg fun e _ => (IsEmpty.false e).elim
  · obtain ⟨e, -, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun b => ‖x b‖₊)
    have hn : ‖x‖ = |x e| := by
      rw [Pi.norm_def, he]; rfl
    rw [hn, sq_abs]; exact hterm e

theorem eq_zero_of_mul_sq_nonpos {a c : ℝ} (hc : 0 < c) (h : c * a ^ 2 ≤ 0) : a = 0 := by
  have h2 : a ^ 2 ≤ 0 := by
    by_contra h'; push_neg at h'; nlinarith [mul_pos hc h']
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg a))

theorem proj_norm_le (hs : ∀ e, 0 < s e) (y : E → ℝ) :
    ‖Γ.proj s y‖ ≤ 2 * Fintype.card E * ‖y‖ := by
  have hy : ∑ e, |y e| ≤ Fintype.card E * ‖y‖ := by
    calc ∑ e, |y e| ≤ ∑ _e : E, ‖y‖ := Finset.sum_le_sum fun e _ => norm_le_pi_norm y e
      _ = _ := by simp
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  rw [Real.norm_eq_abs]
  calc |Γ.proj s y a| ≤ 2 * ∑ e, |y e| := proj_abs_le hs y a
    _ ≤ _ := by linarith

/-- Corollary 3, general form (existence, uniqueness, bound). -/
theorem cor3_general (hs : ∀ e, 0 < s e) {σ β : ℝ} (hβ : 0 ≤ β) (hσβ : β < σ)
    (hsσ : ∀ e, σ ≤ s e) (b : LinearMap.BilinForm ℝ (E → ℝ))
    (hb : ∀ x ∈ Γ.cycles, ∀ x' ∈ Γ.cycles, |b x x'| ≤ β * ‖x‖ * ‖x'‖)
    (lam : (E → ℝ) →ₗ[ℝ] ℝ) (hlam : ∀ x ∈ Γ.cycles, |lam x| ≤ β * ‖x‖) (y : E → ℝ) :
    (∃! y' : E → ℝ, y' ∈ Γ.cycles ∧
      ∀ x ∈ Γ.cycles, sInner s x y' + b x y' = sInner s x y + lam x) ∧
    ∀ y' ∈ Γ.cycles, (∀ x ∈ Γ.cycles, sInner s x y' + b x y' = sInner s x y + lam x) →
      ‖y' - Γ.proj s y‖ ≤ β * (1 + ‖Γ.proj s y‖) / (σ - β) := by
  have hσ : 0 ≤ σ := hβ.trans hσβ.le
  have coer : ∀ x ∈ Γ.cycles, (σ - β) * ‖x‖ ^ 2 ≤ sInner s x x + b x x := by
    intro x hx
    have h1 := norm_sq_le_sInner hσ hsσ x
    have h2 := (abs_le.mp (hb x hx x hx)).1
    nlinarith
  set B : LinearMap.BilinForm ℝ (E → ℝ) := sBil s + b
  have hB : ∀ x y', B x y' = sInner s x y' + b x y' := fun _ _ => rfl
  let T : Γ.cycles →ₗ[ℝ] Module.Dual ℝ Γ.cycles :=
    (B.compl₁₂ Γ.cycles.subtype Γ.cycles.subtype).flip
  have hT : ∀ y' x : Γ.cycles, T y' x = sInner s x y' + b x y' := fun _ _ => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y' hy'
    have h0 : sInner s (y' : E → ℝ) y' + b y' y' = 0 := by
      have := congrArg (fun f => f y') hy'
      simpa [hT] using this
    have := coer y' y'.2
    have hn : ‖(y' : E → ℝ)‖ = 0 :=
      eq_zero_of_mul_sq_nonpos (sub_pos.mpr hσβ) (by linarith)
    exact Subtype.ext (norm_eq_zero.mp hn)
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  -- uniqueness of solutions
  have huniq : ∀ y1 y2 : E → ℝ, y1 ∈ Γ.cycles → y2 ∈ Γ.cycles →
      (∀ x ∈ Γ.cycles, B x y1 = B x y2) → y1 = y2 := by
    intro y1 y2 h1 h2 h
    have hd := Γ.cycles.sub_mem h1 h2
    have := coer _ hd
    have h0 : B (y1 - y2) (y1 - y2) = 0 := by rw [map_sub, h _ hd, sub_self]
    rw [← hB, h0] at this
    have hn : ‖y1 - y2‖ = 0 := eq_zero_of_mul_sq_nonpos (sub_pos.mpr hσβ) this
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  refine ⟨?_, ?_⟩
  · let ℓ : Module.Dual ℝ Γ.cycles :=
      ((sBil s).flip y + lam).comp Γ.cycles.subtype
    obtain ⟨y', hy'⟩ := hsurj ℓ
    refine ⟨y', ⟨y'.2, fun x hx => ?_⟩, fun z ⟨hz, hzeq⟩ => ?_⟩
    · have := congrArg (fun f => f ⟨x, hx⟩) hy'
      simpa [hT, ℓ, sBil_apply] using this
    · refine huniq z y' hz y'.2 fun x hx => ?_
      rw [hB, hB, hzeq x hx]
      have := congrArg (fun f => f ⟨x, hx⟩) hy'
      simpa [hT, ℓ, sBil_apply] using this.symm
  · intro y' hy' heq
    have hP := proj_mem (Γ := Γ) hs y
    set z := y' - Γ.proj s y
    have hz : z ∈ Γ.cycles := Γ.cycles.sub_mem hy' hP
    -- `⟨x, y⟩_s = ⟨x, P y⟩_s` on `X`
    have horth : ∀ x ∈ Γ.cycles, sInner s x y = sInner s x (Γ.proj s y) := by
      intro x hx
      have h := proj_orth (Γ := Γ) hs y x hx
      unfold sInner at h ⊢
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hzeq : sInner s z z + b z z = lam z - b z (Γ.proj s y) := by
      have h1 := heq z hz
      rw [horth z hz] at h1
      have e1 : sInner s z z = sInner s z y' - sInner s z (Γ.proj s y) :=
        (sBil s z).map_sub y' (Γ.proj s y)
      have e2 : b z z = b z y' - b z (Γ.proj s y) := (b z).map_sub y' (Γ.proj s y)
      rw [e1, e2]; linarith
    have hc := coer z hz
    rw [hzeq] at hc
    have h1 := (abs_le.mp (hlam z hz)).2
    have h2 := (abs_le.mp (hb z hz _ hP)).1
    have hzn := norm_nonneg z
    have hPn := norm_nonneg (Γ.proj s y)
    rw [le_div_iff₀ (sub_pos.mpr hσβ)]
    rcases hzn.lt_or_eq with hpos | h0
    · have : (σ - β) * ‖z‖ ^ 2 ≤ β * (1 + ‖Γ.proj s y‖) * ‖z‖ := by nlinarith
      nlinarith
    · rw [← h0]; simp only [zero_mul]; positivity

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
