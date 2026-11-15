import RequestProject.Faltings.Degenerating.Graph.Resistance

/-!
# Faltings (2021), Lemma 6 (p.80)

`c(Γ) := -Σ_v μ′(v) g_Γ(v,v) ≥ 0`, and for every vertex `A`
`g_Γ(K, A) = -g_Γ(A, A) - c(Γ)` (no extra hypothesis).  The estimate
`g_Γ(K, K) ≥ -c(Γ)(2g-2)²/(2g-1)` is proved under `K(v) ≥ 0` for all `v`
(true for semistable dual graphs: a genus-0 vertex has valence `≥ 2`).  The
paper's proof uses `d_v ≥ 0` twice; `Examples/TwoVertex.lean` shows that the
estimate FAILS for a genus-0 leaf (`K = -1` there).

Key identity: `Δ(s)[v ↦ g_Γ(v,v)] = K - (2g-2) μ′` (`laplacian_diag`), which
rests on `g(A_e - B_e, A_e - B_e) = -s_e(1 - w_e)` and `2g μ′ = 2g_v + Σ_{e∋v} w_e`.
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

/-- `c(Γ) = -Σ_v μ′(v) g_Γ(v,v)`. -/
def cGam (s : E → ℝ) : ℝ := -∑ v, Γ.muPrime s v * Γ.gG s v v

/-- `g_Γ(K, A)`. -/
def gKA (s : E → ℝ) (A : V) : ℝ := ∑ v, Γ.canon v * Γ.gG s v A

/-- `g_Γ(K, K)`. -/
def gKK (s : E → ℝ) : ℝ := ∑ v, ∑ w, Γ.canon v * Γ.canon w * Γ.gG s v w

variable {Γ} {s : E → ℝ}

theorem cGam_nonneg (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) : 0 ≤ Γ.cGam s := by
  unfold cGam
  rw [neg_nonneg]
  exact Finset.sum_nonpos fun v _ =>
    mul_nonpos_of_nonneg_of_nonpos (muPrime_nonneg hs v) (gG_diag_nonpos hs hg v)

theorem halfSum_eq (a : E → ℝ) (v : V) :
    Γ.halfSum a v = ∑ e, ((if Γ.src e = v then 1 else 0) + (if Γ.dst e = v then 1 else 0)) * a e := by
  unfold halfSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ => by split_ifs <;> ring

/-- `Δ(s)[v ↦ g_Γ(v,v)] = K - (2g-2) μ′`. -/
theorem laplacian_diag (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (x : V) :
    laplacian Γ.src Γ.dst s (fun y => Γ.gG s y y) x =
      Γ.canon x - (2 * Γ.genusTotal - 2) * Γ.muPrime s x := by
  have hμ := muPrime_sum (Γ := Γ) hs hg
  have h1 : laplacian Γ.src Γ.dst s (fun y => Γ.gG s y y) x =
      2 * laplacian Γ.src Γ.dst s (Γ.gG s x) x +
        ∑ e, ((if Γ.src e = x then 1 else 0) + (if Γ.dst e = x then 1 else 0)) *
          (1 - Γ.weight s e) := by
    simp only [laplacian, divergence, current, gradient, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => diag_edge hs hμ x e
  have h2 : ∑ e, ((if Γ.src e = x then 1 else 0) + (if Γ.dst e = x then 1 else 0)) *
      (1 - Γ.weight s e) = Γ.val x - Γ.halfSum (Γ.weight s) x := by
    rw [val_eq_halfSum, halfSum_eq, halfSum_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  have h3 := gG_poisson hs hg x x
  have h4 := two_g_muPrime (Γ := Γ) (s := s) hg x
  rw [h1, h2, h3]
  simp only [vertexCharge, if_true, canon]
  linarith

/-- **Lemma 6**, identity: `g_Γ(K, A) = -g_Γ(A, A) - c(Γ)` for every vertex `A`. -/
theorem lemma6_rel (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (A : V) :
    Γ.gKA s A = -Γ.gG s A A - Γ.cGam s := by
  haveI : Nonempty V := ⟨A⟩
  have hμ := muPrime_sum (Γ := Γ) hs hg
  set f : V → ℝ := fun y => Γ.gKA s y + Γ.gG s y y
  have hharm : ∀ y, laplacian Γ.src Γ.dst s f y = laplacian Γ.src Γ.dst s (fun _ => 0) y := by
    intro y
    have hz : laplacian Γ.src Γ.dst s (fun _ : V => (0:ℝ)) y = 0 := by
      simp [laplacian, divergence, current, gradient]
    rw [hz, finiteLaplacian_add]
    have hw : laplacian Γ.src Γ.dst s (fun y => Γ.gKA s y) y =
        ∑ v, Γ.canon v * laplacian Γ.src Γ.dst s (Γ.gG s v) y :=
      laplacian_weighted Γ.src Γ.dst s Γ.canon (fun v => Γ.gG s v) y
    rw [hw, laplacian_diag hs hg]
    simp_rw [gG_poisson hs hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, canon_sum]
    simp [vertexCharge]
  obtain ⟨c, hc⟩ := Γ.eq_add_const_of_laplacian_eq hs f _ hharm A
  have hmean : ∑ y, Γ.muPrime s y * f y = -Γ.cGam s := by
    simp only [f, gKA, mul_add, Finset.sum_add_distrib, Finset.mul_sum, cGam, neg_neg]
    rw [Finset.sum_comm]
    simp_rw [mul_left_comm (Γ.muPrime s _) (Γ.canon _), ← Finset.mul_sum, gG_mean hs hg,
      mul_zero, Finset.sum_const_zero, zero_add]
  have hc' : c = -Γ.cGam s := by
    rw [← hmean]
    simp_rw [hc, zero_add, ← Finset.sum_mul, hμ, one_mul]
  have := hc A
  simp only [f, zero_add, hc'] at this
  linarith

/-- `g_Γ(K,K) = Σ_v K(v) g_Γ(K, v)`. -/
theorem gKK_eq :
    Γ.gKK s = ∑ w, Γ.canon w * Γ.gKA s w := by
  unfold gKK gKA
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by ring

/-- **Lemma 6**, estimate, under `K(v) ≥ 0` for all `v`:
`g_Γ(K, K) ≥ -c(Γ)(2g-2)²/(2g-1)`. -/
theorem lemma6_ineq (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (hK : ∀ v, 0 ≤ Γ.canon v) :
    -(Γ.cGam s * (2 * Γ.genusTotal - 2) ^ 2 / (2 * Γ.genusTotal - 1)) ≤ Γ.gKK s := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : (Module.finrank ℝ Γ.cycles) = 0 := by
      have : Subsingleton (E → ℝ) := by
        have : IsEmpty E := ⟨fun e => (IsEmpty.false (Γ.src e)).elim⟩
        infer_instance
      exact Module.finrank_zero_of_subsingleton
    simp [genusTotal, this] at hg
  have hg1 : (1 : ℝ) ≤ Γ.genusTotal := by exact_mod_cast hg
  -- `g(K, v) ≥ (2g-2) g(v,v)` by the minimum principle and `K ≥ 0`
  have hKv : ∀ v, (2 * Γ.genusTotal - 2) * Γ.gG s v v ≤ Γ.gKA s v := by
    intro v
    rw [← canon_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
      (by rw [gG_symm hs hg w v]; exact gG_min hs hg v w) (hK w)
  have hstep : (2 * Γ.genusTotal - 2) * ∑ v, Γ.canon v * Γ.gG s v v ≤ Γ.gKK s := by
    rw [gKK_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => by
      have := mul_le_mul_of_nonneg_left (hKv v) (hK v); linarith
  have hsub : ∑ v, Γ.canon v * Γ.gG s v v = -Γ.gKK s - (2 * Γ.genusTotal - 2) * Γ.cGam s := by
    have : ∀ v, Γ.gG s v v = -Γ.gKA s v - Γ.cGam s := fun v => by
      rw [lemma6_rel hs hg v]; ring
    simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, canon_sum, mul_neg,
      Finset.sum_neg_distrib, ← gKK_eq]
  rw [hsub] at hstep
  rw [neg_le, le_div_iff₀ (by linarith)]
  nlinarith

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
