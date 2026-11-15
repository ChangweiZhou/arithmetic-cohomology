import RequestProject.Faltings.Degenerating.Graph.Green

/-!
# The minimum principle for the graph Green function (Faltings 2021, p.79)

If `μ ≥ 0` (and `Σ μ = 1`), then `B ↦ g(A,B)` takes its minimum at `B = A`.
The paper's argument: at a minimum `B ≠ A`, `Δφ(B) = μ(B) ≥ 0` forces all
neighbours to be minima too; connectedness then makes `A` a minimum.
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

variable {Γ : GenusGraph V E} {s : E → ℝ}

/-- At a minimum `v` of `φ` where `Δφ(v) ≥ 0`, every neighbour is a minimum. -/
theorem nbr_min (hs : ∀ e, 0 < s e) (φ : V → ℝ) (m : ℝ) (hmin : ∀ x, m ≤ φ x)
    (v : V) (hv : φ v = m) (hlap : 0 ≤ laplacian Γ.src Γ.dst s φ v) (e : E) :
    (Γ.src e = v → φ (Γ.dst e) = m) ∧ (Γ.dst e = v → φ (Γ.src e) = m) := by
  set t : E → ℝ := fun f => (if Γ.src f = v then current Γ.src Γ.dst s φ f else 0) -
    (if Γ.dst f = v then current Γ.src Γ.dst s φ f else 0) with ht
  have hle : ∀ f, t f ≤ 0 := by
    intro f
    simp only [ht, current, gradient]
    have h1 := hmin (Γ.src f); have h2 := hmin (Γ.dst f); have h3 := hs f
    by_cases a : Γ.src f = v <;> by_cases b : Γ.dst f = v <;> simp only [a, b, if_true, if_false]
    · simp
    · rw [hv, sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le
    · rw [hv, zero_sub, neg_nonpos]; exact div_nonneg (by linarith) h3.le
    · simp
  have hsum : ∑ f, t f = laplacian Γ.src Γ.dst s φ v := rfl
  have hall : ∀ f, t f = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonpos fun f _ => hle f).mp
      (le_antisymm (Finset.sum_nonpos fun f _ => hle f) (hsum ▸ hlap))
    exact fun f => this f (Finset.mem_univ f)
  have he := hall e
  simp only [ht, current, gradient] at he
  have h3 := (hs e).ne'
  refine ⟨fun a => ?_, fun b => ?_⟩
  · by_cases b : Γ.dst e = v
    · rw [b, hv]
    · simp only [a, b, if_true, if_false, sub_zero, div_eq_zero_iff, h3, or_false] at he
      rw [hv] at he; linarith
  · by_cases a : Γ.src e = v
    · rw [a, hv]
    · simp only [a, b, if_true, if_false, zero_sub, neg_eq_zero, div_eq_zero_iff, h3,
        or_false] at he
      rw [hv] at he; linarith

/-- **Minimum principle** (p.79): for `μ ≥ 0`, `g(A,B) ≥ g(A,A)` for all `B`. -/
theorem green_min (hs : ∀ e, 0 < s e) {μ : V → ℝ} (hμ : ∑ v, μ v = 1) (hμ0 : ∀ v, 0 ≤ μ v)
    (A B : V) : Γ.green s μ A A ≤ Γ.green s μ A B := by
  classical
  set φ := Γ.green s μ A
  obtain ⟨q, -, hq⟩ := Finset.exists_min_image Finset.univ φ ⟨A, Finset.mem_univ A⟩
  set m := φ q
  have hmin : ∀ x, m ≤ φ x := fun x => hq x (Finset.mem_univ x)
  suffices φ A = m by rw [this]; exact hmin B
  by_contra hA
  have hclosed : ∀ e : E, (φ (Γ.src e) = m ↔ φ (Γ.dst e) = m) := by
    intro e
    have key : ∀ v, φ v = m → 0 ≤ laplacian Γ.src Γ.dst s φ v := by
      intro v hv
      have hvA : v ≠ A := fun h => hA (h ▸ hv)
      rw [green_poisson hs hμ]
      simp [vertexCharge, hvA, hμ0 v]
    constructor
    · intro h; exact (nbr_min hs φ m hmin _ h (key _ h) e).1 rfl
    · intro h; exact (nbr_min hs φ m hmin _ h (key _ h) e).2 rfl
  have := eq_of_edgeReachable Γ.src Γ.dst (fun x => if φ x = m then (1:ℝ) else 0)
    (fun e => by simp only [hclosed e]) (Γ.conn q A)
  have hq' : φ q = m := rfl
  simp only [hq', hA, if_true, if_false] at this
  norm_num at this

/-- Consequence (p.79): with `μ ≥ 0`, `g(A,A) ≤ 0` also follows from averaging. -/
theorem green_diag_le_mean (hs : ∀ e, 0 < s e) {μ : V → ℝ} (hμ : ∑ v, μ v = 1)
    (hμ0 : ∀ v, 0 ≤ μ v) (A : V) : Γ.green s μ A A ≤ 0 := by
  have h := green_mean (Γ := Γ) (s := s) hμ A
  have : ∑ x, μ x * Γ.green s μ A A ≤ ∑ x, μ x * Γ.green s μ A x :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (green_min hs hμ hμ0 A x) (hμ0 x)
  rw [← Finset.sum_mul, hμ, one_mul, h] at this
  exact this

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
