import RequestProject.Faltings.Degenerating.Graph.Lemma6

/-!
# The two-vertex graph: separating node, and a Lemma 6 counterexample

`twoV g₁ g₂`: vertices `0, 1` of genera `g₁, g₂`, one edge `0 → 1` of length
`t = s ()`.  For `g = g₁ + g₂ > 0` everything is computed in closed form:
`rank X = 0`, `w = 0`, `μ′ = (g₁/g, g₂/g)`,
`g_Γ(0,0) = -t g₂²/g²`, `g_Γ(1,1) = -t g₁²/g²`, `g_Γ(0,1) = +t g₁ g₂/g²`,
`c(Γ) = t g₁ g₂/g²`, `g_Γ(K,K) = -t (g₁ - g₂)²/g²`.

The genus-0 leaf (`g₁ = 2`, `g₂ = 0`, `t = 1`) has `K(1) = -1` and violates the
estimate of Lemma 6: `g_Γ(K,K) = -1 < 0 = -c(Γ)(2g-2)²/(2g-1)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

/-- One edge between two vertices of genera `g₁, g₂`. -/
def twoV (g₁ g₂ : ℕ) : GenusGraph (Fin 2) Unit where
  src := fun _ => 0
  dst := fun _ => 1
  genus := ![g₁, g₂]
  conn := by
    have e : EdgeReachable (V := Fin 2) (fun _ : Unit => 0) (fun _ => 1) 0 1 := .edge ()
    intro v w
    fin_cases v <;> fin_cases w
    exacts [.refl _, e, e.symm, .refl _]

namespace TwoV

variable {g₁ g₂ : ℕ} {s : Unit → ℝ}

@[simp] theorem src (e : Unit) : (twoV g₁ g₂).src e = 0 := rfl
@[simp] theorem dst (e : Unit) : (twoV g₁ g₂).dst e = 1 := rfl
@[simp] theorem genus0 : (twoV g₁ g₂).genus 0 = g₁ := rfl
@[simp] theorem genus1 : (twoV g₁ g₂).genus 1 = g₂ := rfl

theorem lap (φ : Fin 2 → ℝ) :
    laplacian (twoV g₁ g₂).src (twoV g₁ g₂).dst s φ 0 = (φ 0 - φ 1) / s () ∧
    laplacian (twoV g₁ g₂).src (twoV g₁ g₂).dst s φ 1 = -((φ 0 - φ 1) / s ()) := by
  simp [laplacian, divergence, current, gradient]

theorem finrank : Module.finrank ℝ (twoV g₁ g₂).cycles = 0 := by
  have := (twoV g₁ g₂).finrank_cycles_add_card
  rw [Fintype.card_fin, Fintype.card_unit] at this; omega

theorem genusTotal : (twoV g₁ g₂).genusTotal = g₁ + g₂ := by
  unfold GenusGraph.genusTotal; rw [finrank]; simp [Fin.sum_univ_two]

theorem weight (hs : ∀ e, 0 < s e) : (twoV g₁ g₂).weight s () = 0 := by
  have h := (twoV g₁ g₂).sum_weight hs
  simp only [finrank, Finset.univ_unique, Finset.sum_singleton, CharP.cast_eq_zero] at h
  exact h

theorem muPrime (hs : ∀ e, 0 < s e) :
    (twoV g₁ g₂).muPrime s 0 = g₁ / (g₁ + g₂ : ℝ) ∧
    (twoV g₁ g₂).muPrime s 1 = g₂ / (g₁ + g₂ : ℝ) := by
  simp [GenusGraph.muPrime, GenusGraph.halfSum, weight hs, genusTotal]

theorem canon : (twoV g₁ g₂).canon 0 = 2 * g₁ - 1 ∧ (twoV g₁ g₂).canon 1 = 2 * g₂ - 1 := by
  simp [GenusGraph.canon, GenusGraph.val]; constructor <;> ring

/-- Closed form of `g_Γ` on the two-vertex graph. -/
def G (g₁ g₂ : ℕ) (t : ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![-(t * g₂ ^ 2 / (g₁ + g₂) ^ 2), t * g₁ * g₂ / (g₁ + g₂) ^ 2],
    ![t * g₁ * g₂ / (g₁ + g₂) ^ 2, -(t * g₁ ^ 2 / (g₁ + g₂) ^ 2)]]

theorem gG (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) (p : Fin 2) :
    (twoV g₁ g₂).gG s p = G g₁ g₂ (s ()) p := by
  have hg' : (0 : ℝ) < g₁ + g₂ := by exact_mod_cast hg
  have hgt : 0 < (twoV g₁ g₂).genusTotal := by rw [genusTotal]; exact hg
  have hμ := (twoV g₁ g₂).muPrime_sum hs hgt
  have ht := (hs ()).ne'
  obtain ⟨m0, m1⟩ := muPrime (g₁ := g₁) (g₂ := g₂) hs
  refine (GenusGraph.green_unique hs hμ p _ (fun v => ?_) ?_).symm
  · obtain ⟨l0, l1⟩ := lap (g₁ := g₁) (g₂ := g₂) (s := s) (G g₁ g₂ (s ()) p)
    revert v
    rw [Fin.forall_fin_two]
    rw [l0, l1, m0, m1]
    revert p
    rw [Fin.forall_fin_two]
    refine ⟨fun _ _ => ⟨?_, ?_⟩, fun _ _ => ⟨?_, ?_⟩⟩ <;>
      (simp [G, vertexCharge]; try (field_simp; ring))
  · simp only [Fin.sum_univ_two, m0, m1]
    revert p
    rw [Fin.forall_fin_two]
    constructor <;> (simp [G]; try (field_simp; ring))

theorem cGam (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) :
    (twoV g₁ g₂).cGam s = s () * g₁ * g₂ / (g₁ + g₂) ^ 2 := by
  have hg' : (0 : ℝ) < g₁ + g₂ := by exact_mod_cast hg
  obtain ⟨m0, m1⟩ := muPrime (g₁ := g₁) (g₂ := g₂) hs
  simp only [GenusGraph.cGam, Fin.sum_univ_two, m0, m1, gG hs hg]
  simp [G]; field_simp

theorem gKK (hs : ∀ e, 0 < s e) (hg : 0 < g₁ + g₂) :
    (twoV g₁ g₂).gKK s = -(s () * ((g₁ : ℝ) - g₂) ^ 2 / (g₁ + g₂) ^ 2) := by
  have hg' : (0 : ℝ) < g₁ + g₂ := by exact_mod_cast hg
  obtain ⟨k0, k1⟩ := canon (g₁ := g₁) (g₂ := g₂)
  simp only [GenusGraph.gKK, Fin.sum_univ_two, k0, k1, gG hs hg]
  simp [G]; field_simp; ring

end TwoV

/-- **Lemma 6's estimate needs `K ≥ 0`.**  For the genus-0 leaf (`g₁ = 2`,
`g₂ = 0`, unit length) the identity part holds but the estimate fails. -/
theorem lemma6_ineq_fails_genus0_leaf :
    (twoV 2 0).canon 1 = -1 ∧ (twoV 2 0).gKK (fun _ => 1) = -1 ∧
    (twoV 2 0).cGam (fun _ => 1) = 0 ∧
    ¬ (-((twoV 2 0).cGam (fun _ => 1) * (2 * (twoV 2 0).genusTotal - 2) ^ 2 /
        (2 * (twoV 2 0).genusTotal - 1)) ≤ (twoV 2 0).gKK (fun _ => 1)) := by
  have hs : ∀ e : Unit, (0:ℝ) < (fun _ => 1) e := fun _ => one_pos
  have h1 := TwoV.gKK (g₁ := 2) (g₂ := 0) hs (by norm_num)
  have h2 := TwoV.cGam (g₁ := 2) (g₂ := 0) hs (by norm_num)
  norm_num at h1 h2
  refine ⟨by norm_num [TwoV.canon], h1, h2, ?_⟩
  rw [h1, h2]; norm_num

end ArithCoh.Faltings.Degenerating.Graph
