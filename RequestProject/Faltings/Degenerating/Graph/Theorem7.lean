import RequestProject.Faltings.Degenerating.Graph.Lemma6

/-!
# Faltings (2021), Theorem 7: the graph algebra (pp.82–83)

* `rhs7 = g_Γ(K,K) + 4(g-1)c(Γ) + Σ s_e + (g-1)/(3g) Σ w_e² s_e` (the graph
  part of Theorem 7; the `-6 log det Y` term is separate);
* `rhs82` = p.82's second display, with `g_Γ(M_e,M_e)` the bilinear midpoint
  value on the original graph; `rhs82_eq_rhs7`: they are EQUAL;
* `rhs82first` = the same expression with p.82's first coefficient
  `2 Σ (2 - w_e) s_e`; `rhs82first_eq`: it exceeds `rhs7` by `Σ (2 - w_e) s_e`;
* `rhs7_lower`: Theorem 7's lower bound (needs Lemma 6's hypothesis `K ≥ 0`);
* `rhs7_scale`: degree-1 homogeneity in `s`.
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

/-- The graph part of Theorem 7's right-hand side. -/
def rhs7 (s : E → ℝ) : ℝ :=
  Γ.gKK s + 4 * ((Γ.genusTotal : ℝ) - 1) * Γ.cGam s + ∑ e, s e +
    ((Γ.genusTotal : ℝ) - 1) / (3 * Γ.genusTotal) * ∑ e, Γ.weight s e ^ 2 * s e

/-- `g_Γ(M_e, M_e)` with `M_e = (A_e + B_e)/2` on the original graph (p.82). -/
def gMid (s : E → ℝ) (e : E) : ℝ :=
  Γ.greenB s (Γ.muPrime s) (midpt (Γ.src e) (Γ.dst e)) (midpt (Γ.src e) (Γ.dst e))

/-- p.82's display with coefficient `k` in front of `Σ (2 - w_e) s_e`
(`k = 1`: second display; `k = 2`: first display). -/
def rhs82k (k : ℝ) (s : E → ℝ) : ℝ :=
  -Γ.gKK s - 4 * ∑ v, ((Γ.genus v : ℝ) - 1) * Γ.gG s v v - 4 * ∑ e, Γ.gMid s e +
    k * ∑ e, (2 - Γ.weight s e) * s e +
    ((Γ.genusTotal : ℝ) - 1) / (3 * Γ.genusTotal) * ∑ e, Γ.weight s e ^ 2 * s e

/-- p.82, second display. -/
def rhs82 (s : E → ℝ) : ℝ := Γ.rhs82k 1 s

/-- p.82, first display's coefficient. -/
def rhs82first (s : E → ℝ) : ℝ := Γ.rhs82k 2 s

variable {Γ} {s : E → ℝ}

theorem sum_val_mul (D : V → ℝ) :
    ∑ v, (Γ.val v : ℝ) * D v = ∑ e, (D (Γ.src e) + D (Γ.dst e)) := by
  simp_rw [val_eq_halfSum, halfSum, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e => (if Γ.dst e = v then (1:ℝ) else 0) * D v)]
  simp [ite_mul]

theorem gMid_eq (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (e : E) :
    Γ.gMid s e = (Γ.gG s (Γ.src e) (Γ.src e) + Γ.gG s (Γ.dst e) (Γ.dst e)) / 2 +
      s e * (1 - Γ.weight s e) / 4 := by
  have hμ := muPrime_sum (Γ := Γ) hs hg
  rw [gMid, greenB_midpoint hs hμ, (greenB_edge hs hμ e).1]; simp only [gG]; ring

theorem sum_canon_diag (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) :
    ∑ v, Γ.canon v * Γ.gG s v v = -Γ.gKK s - (2 * Γ.genusTotal - 2) * Γ.cGam s := by
  haveI : Nonempty V := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exfalso
      have : Subsingleton (E → ℝ) := by
        have : IsEmpty E := ⟨fun e => (IsEmpty.false (Γ.src e)).elim⟩
        infer_instance
      simp [genusTotal, Module.finrank_zero_of_subsingleton] at hg
    · exact hV
  have : ∀ v, Γ.gG s v v = -Γ.gKA s v - Γ.cGam s := fun v => by rw [lemma6_rel hs hg v]; ring
  simp_rw [this, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, canon_sum, mul_neg,
    Finset.sum_neg_distrib, ← gKK_eq]

/-- **p.82 second display = Theorem 7** (graph part). -/
theorem rhs82_eq_rhs7 (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) :
    Γ.rhs82 s = Γ.rhs7 s := by
  have h1 : ∑ e, Γ.gMid s e = (∑ v, (Γ.val v : ℝ) * Γ.gG s v v) / 2 +
      (∑ e, s e - ∑ e, Γ.weight s e * s e) / 4 := by
    rw [sum_val_mul, Finset.sum_congr rfl fun e _ => gMid_eq hs hg e, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_sub_distrib]
    congr 2
    exact Finset.sum_congr rfl fun e _ => by ring
  have h2 : ∑ v, ((Γ.genus v : ℝ) - 1) * Γ.gG s v v =
      (∑ v, Γ.canon v * Γ.gG s v v - ∑ v, (Γ.val v : ℝ) * Γ.gG s v v) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun v _ => by simp only [canon]; ring
  have h3 : ∑ e, (2 - Γ.weight s e) * s e = 2 * ∑ e, s e - ∑ e, Γ.weight s e * s e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  simp only [rhs82, rhs82k, rhs7]
  rw [h1, h2, h3, sum_canon_diag hs hg]
  ring

/-- With p.82's first coefficient `2 Σ(2 - w_e)s_e`, the expression is NOT Theorem 7's:
it exceeds it by `Σ (2 - w_e) s_e`. -/
theorem rhs82first_eq (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) :
    Γ.rhs82first s = Γ.rhs7 s + ∑ e, (2 - Γ.weight s e) * s e := by
  rw [← rhs82_eq_rhs7 hs hg]
  simp only [rhs82first, rhs82, rhs82k]; ring

/-- The excess `Σ(2 - w_e)s_e` is positive as soon as there is an edge. -/
theorem excess_pos (hs : ∀ e, 0 < s e) [Nonempty E] : 0 < ∑ e, (2 - Γ.weight s e) * s e :=
  Finset.sum_pos (fun e _ => mul_pos (by linarith [weight_le_one (Γ := Γ) hs e]) (hs e))
    Finset.univ_nonempty

/-- Theorem 7's lower bound (p.83), under Lemma 6's hypothesis `K ≥ 0`. -/
theorem rhs7_lower (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (hK : ∀ v, 0 ≤ Γ.canon v) :
    4 * Γ.genusTotal * ((Γ.genusTotal : ℝ) - 1) * Γ.cGam s / (2 * Γ.genusTotal - 1) +
      ((Γ.genusTotal : ℝ) - 1) / (3 * Γ.genusTotal) * ∑ e, Γ.weight s e ^ 2 * s e +
      ∑ e, s e ≤ Γ.rhs7 s := by
  have h := lemma6_ineq hs hg hK
  have hg1 : (1 : ℝ) ≤ Γ.genusTotal := by exact_mod_cast hg
  have hpos : (0 : ℝ) < 2 * Γ.genusTotal - 1 := by linarith
  have key : 4 * Γ.genusTotal * ((Γ.genusTotal : ℝ) - 1) * Γ.cGam s / (2 * Γ.genusTotal - 1) =
      -(Γ.cGam s * (2 * Γ.genusTotal - 2) ^ 2 / (2 * Γ.genusTotal - 1)) +
        4 * ((Γ.genusTotal : ℝ) - 1) * Γ.cGam s := by
    have hne : (2 * (Γ.genusTotal : ℝ) - 1) ≠ 0 := hpos.ne'
    rw [neg_div', div_add' _ _ _ hne, div_left_inj' hne]; ring
  rw [key]; unfold rhs7; linarith

theorem gKK_scale (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) {c : ℝ} (hc : 0 < c) :
    Γ.gKK (fun e => c * s e) = c * Γ.gKK s := by
  simp only [gKK, gG_scale hs hg hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring

theorem cGam_scale (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) {c : ℝ} (hc : 0 < c) :
    Γ.cGam (fun e => c * s e) = c * Γ.cGam s := by
  simp only [cGam, gG_scale hs hg hc, muPrime_scale hs hc, Finset.mul_sum, mul_neg]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by ring

/-- Degree-1 homogeneity of `rhs7` in `s`. -/
theorem rhs7_scale (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) {c : ℝ} (hc : 0 < c) :
    Γ.rhs7 (fun e => c * s e) = c * Γ.rhs7 s := by
  have h1 : ∑ e, c * s e = c * ∑ e, s e := (Finset.mul_sum _ _ _).symm
  have h2 : ∑ e, Γ.weight s e ^ 2 * (c * s e) = c * ∑ e, Γ.weight s e ^ 2 * s e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e _ => by ring
  simp only [rhs7, gKK_scale hs hg hc, cGam_scale hs hg hc, weight_scale hs hc, h1, h2]
  ring

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
