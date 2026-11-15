import RequestProject.Faltings.Degenerating.Graph.MinPrinciple

/-!
# The measure `μ′`, the canonical divisor `K`, and `g_Γ` (Faltings 2021, pp.77–79)

* `genusTotal Γ = Σ_v g_v + rank H₁(Γ)` (the genus `g`);
* `muPrime Γ s v = g_v/g + Σ_{e ∋ v} w_e/(2g)`, where the sum runs over
  half-edges, so a loop at `v` contributes `w_e/g`; it is a probability
  measure (`muPrime_sum`, `muPrime_nonneg`) and is invariant under `s ↦ c s`;
* `canon Γ v = K(v) = 2g_v - 2 + val(v)` (loops counted twice), of degree
  `2g - 2`;
* `gG Γ s = g_Γ`, the Green function for `μ′`, with symmetry, degree-1
  homogeneity, the minimum principle and `g_Γ(A,A) ≤ 0`.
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

/-- The genus `g = Σ_v g_v + rank H₁(Γ)`. -/
def genusTotal : ℕ := (∑ v, Γ.genus v) + Module.finrank ℝ Γ.cycles

/-- Valence (number of half-edges at `v`; a loop counts twice). -/
def val (v : V) : ℕ :=
  (Finset.univ.filter fun e => Γ.src e = v).card + (Finset.univ.filter fun e => Γ.dst e = v).card

/-- Half-edge sum `Σ_{e ∋ v} a_e` (a loop at `v` counts twice). -/
def halfSum (a : E → ℝ) (v : V) : ℝ :=
  (∑ e, if Γ.src e = v then a e else 0) + ∑ e, if Γ.dst e = v then a e else 0

/-- The vertex measure `μ′(v) = g_v/g + Σ_{e ∋ v} w_e/(2g)` (p.77). -/
def muPrime (s : E → ℝ) (v : V) : ℝ :=
  (Γ.genus v : ℝ) / Γ.genusTotal + Γ.halfSum (Γ.weight s) v / (2 * Γ.genusTotal)

/-- The canonical divisor `K(v) = deg(ω|C_v) = 2g_v - 2 + val(v)` (p.79). -/
def canon (v : V) : ℝ := 2 * (Γ.genus v : ℝ) - 2 + Γ.val v

/-- The graph Green function `g_Γ` (p.79). -/
def gG (s : E → ℝ) : V → V → ℝ := Γ.green s (Γ.muPrime s)

variable {Γ} {s : E → ℝ}

theorem sum_halfSum (a : E → ℝ) : ∑ v, Γ.halfSum a v = 2 * ∑ e, a e := by
  unfold halfSum
  rw [Finset.sum_add_distrib]
  have h1 : ∑ v, ∑ e, (if Γ.src e = v then a e else 0) = ∑ e, a e := by
    rw [Finset.sum_comm]; simp
  have h2 : ∑ v, ∑ e, (if Γ.dst e = v then a e else 0) = ∑ e, a e := by
    rw [Finset.sum_comm]; simp
  rw [h1, h2]; ring

theorem val_eq_halfSum (v : V) : (Γ.val v : ℝ) = Γ.halfSum (fun _ => 1) v := by
  unfold val halfSum
  rw [Finset.sum_boole, Finset.sum_boole]
  push_cast; rfl

theorem halfSum_nonneg {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (v : V) : 0 ≤ Γ.halfSum a v := by
  unfold halfSum
  exact add_nonneg (Finset.sum_nonneg fun e _ => by split_ifs <;> simp [ha])
    (Finset.sum_nonneg fun e _ => by split_ifs <;> simp [ha])

theorem muPrime_nonneg (hs : ∀ e, 0 < s e) (v : V) : 0 ≤ Γ.muPrime s v := by
  unfold muPrime
  have := halfSum_nonneg (Γ := Γ) (weight_nonneg (Γ := Γ) hs) v
  positivity

/-- `μ′` is a probability measure. -/
theorem muPrime_sum (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) : ∑ v, Γ.muPrime s v = 1 := by
  unfold muPrime
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, sum_halfSum, Γ.sum_weight hs]
  have hg' : (Γ.genusTotal : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp
  simp [genusTotal]

/-- `2g μ′(v) = 2g_v + Σ_{e∋v} w_e`. -/
theorem two_g_muPrime (hg : 0 < Γ.genusTotal) (v : V) :
    2 * Γ.genusTotal * Γ.muPrime s v = 2 * Γ.genus v + Γ.halfSum (Γ.weight s) v := by
  unfold muPrime
  have hg' : (Γ.genusTotal : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  field_simp

theorem muPrime_scale (hs : ∀ e, 0 < s e) {c : ℝ} (hc : 0 < c) :
    Γ.muPrime (fun e => c * s e) = Γ.muPrime s := by
  funext v; simp only [muPrime, halfSum, weight_scale hs hc]

/-- `deg K = Σ_v K(v) = 2g - 2`. -/
theorem canon_sum [Nonempty V] : ∑ v, Γ.canon v = 2 * Γ.genusTotal - 2 := by
  have hrank := Γ.finrank_cycles_add_card
  have hval : ∑ v, (Γ.val v : ℝ) = 2 * Fintype.card E := by
    simp_rw [val_eq_halfSum]; rw [sum_halfSum]; simp
  have hr : (Module.finrank ℝ Γ.cycles : ℝ) + Fintype.card V = Fintype.card E + 1 := by
    exact_mod_cast hrank
  simp only [canon, Finset.sum_add_distrib, Finset.sum_sub_distrib, hval, genusTotal]
  push_cast
  rw [← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-! ### `g_Γ` -/

theorem gG_poisson (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (p v : V) :
    laplacian Γ.src Γ.dst s (Γ.gG s p) v = Γ.muPrime s v - vertexCharge p v :=
  green_poisson hs (muPrime_sum hs hg) p v

theorem gG_mean (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (p : V) :
    ∑ x, Γ.muPrime s x * Γ.gG s p x = 0 :=
  green_mean (muPrime_sum hs hg) p

theorem gG_symm (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (p q : V) :
    Γ.gG s p q = Γ.gG s q p :=
  green_symm hs (muPrime_sum hs hg) p q

/-- Degree-1 homogeneity of `g_Γ` in `s`. -/
theorem gG_scale (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) {c : ℝ} (hc : 0 < c)
    (p q : V) : Γ.gG (fun e => c * s e) p q = c * Γ.gG s p q := by
  simp only [gG, muPrime_scale hs hc]
  exact green_scale hs (muPrime_sum hs hg) hc p q

/-- Minimum principle for `g_Γ`. -/
theorem gG_min (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (A B : V) :
    Γ.gG s A A ≤ Γ.gG s A B :=
  green_min hs (muPrime_sum hs hg) (muPrime_nonneg hs) A B

theorem gG_diag_nonpos (hs : ∀ e, 0 < s e) (hg : 0 < Γ.genusTotal) (A : V) :
    Γ.gG s A A ≤ 0 :=
  green_diag_nonpos hs (muPrime_sum hs hg) A

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
