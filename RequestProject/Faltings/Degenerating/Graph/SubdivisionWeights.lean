import RequestProject.Faltings.Degenerating.Graph.SubdivisionGreen

/-!
# Weights and genus of the subdivided graph (Faltings 2021, p.79 Remark)

Subdividing `e₀` at its midpoint splits it into two edges with half the
invariants: each half has length `s_{e₀}/2` and weight `w_{e₀}/2`
(`subdiv_weight_half`, `subdiv_weight_none`); all other weights are unchanged
(`subdiv_weight_other`), and the genus is unchanged (`subdiv_genusTotal`).
Weights are measure-independent, so they are computed from `green_edge` with
the push-forward of a point mass.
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

variable {Γ : GenusGraph V E} {e₀ : E} {s : E → ℝ}

private theorem pt_sum (a : V) : ∑ v, vertexCharge a v = 1 := by simp [vertexCharge]

theorem subdiv_weight_half (hs : ∀ e, 0 < s e) :
    (Γ.subdiv e₀).weight (sdLen e₀ s) (some e₀) = Γ.weight s e₀ / 2 := by
  set μ := vertexCharge (Γ.src e₀)
  have hμ : ∑ v, μ v = 1 := pt_sum _
  have h := green_edge (Γ := Γ.subdiv e₀) (sdLen_pos (e₀ := e₀) hs) (muExt_sum hμ) (some e₀)
  have hR := green_edge (Γ := Γ) hs hμ e₀
  have hsym := green_symm (Γ := Γ) hs hμ (Γ.dst e₀) (Γ.src e₀)
  have hsrc : (Γ.subdiv e₀).src (some e₀) = some (Γ.src e₀) := rfl
  have hdst : (Γ.subdiv e₀).dst (some e₀) = none := by simp [subdiv, sdDst]
  rw [hsrc, hdst, subdiv_green_old hs hμ, subdiv_green_mid hs hμ, greenB_dipole] at h
  simp only [ext, sdLen, if_true] at h
  have h0 := (hs e₀).ne'
  have key : s e₀ * (Γ.subdiv e₀).weight (sdLen e₀ s) (some e₀) = s e₀ * (Γ.weight s e₀ / 2) := by
    linear_combination (-2) * h + (1/2) * hR + (1/2) * hsym
  exact mul_left_cancel₀ h0 key

theorem subdiv_weight_none (hs : ∀ e, 0 < s e) :
    (Γ.subdiv e₀).weight (sdLen e₀ s) none = Γ.weight s e₀ / 2 := by
  set μ := vertexCharge (Γ.src e₀)
  have hμ : ∑ v, μ v = 1 := pt_sum _
  have h := green_edge (Γ := Γ.subdiv e₀) (sdLen_pos (e₀ := e₀) hs) (muExt_sum hμ) none
  have hR := green_edge (Γ := Γ) hs hμ e₀
  have hsym := green_symm (Γ := Γ) hs hμ (Γ.dst e₀) (Γ.src e₀)
  have hsym' := green_symm (sdLen_pos (e₀ := e₀) hs) (muExt_sum hμ) none
    (some (Γ.dst e₀)) (Γ := Γ.subdiv e₀)
  have hsrc : (Γ.subdiv e₀).src none = none := rfl
  have hdst : (Γ.subdiv e₀).dst none = some (Γ.dst e₀) := rfl
  rw [hsrc, hdst, hsym', subdiv_green_old hs hμ, subdiv_green_mid hs hμ, greenB_dipole] at h
  simp only [ext, sdLen] at h
  have h0 := (hs e₀).ne'
  have key : s e₀ * (Γ.subdiv e₀).weight (sdLen e₀ s) none = s e₀ * (Γ.weight s e₀ / 2) := by
    linear_combination (-2) * h + (1/2) * hR + (-3/2) * hsym
  exact mul_left_cancel₀ h0 key

theorem subdiv_weight_other (hs : ∀ e, 0 < s e) {e : E} (he : e ≠ e₀) :
    (Γ.subdiv e₀).weight (sdLen e₀ s) (some e) = Γ.weight s e := by
  set μ := vertexCharge (Γ.src e₀)
  have hμ : ∑ v, μ v = 1 := pt_sum _
  have h := green_edge (Γ := Γ.subdiv e₀) (sdLen_pos (e₀ := e₀) hs) (muExt_sum hμ) (some e)
  have hR := green_edge (Γ := Γ) hs hμ e
  have hsrc : (Γ.subdiv e₀).src (some e) = some (Γ.src e) := rfl
  have hdst : (Γ.subdiv e₀).dst (some e) = some (Γ.dst e) := by simp [subdiv, sdDst, he]
  rw [hsrc, hdst, subdiv_green_old hs hμ, subdiv_green_old hs hμ] at h
  simp only [ext, sdLen, he, if_false] at h
  have h0 := (hs e).ne'
  have : s e * (1 - (Γ.subdiv e₀).weight (sdLen e₀ s) (some e)) = s e * (1 - Γ.weight s e) := by
    linarith
  have := mul_left_cancel₀ h0 this
  linarith

/-- Subdivision does not change the genus. -/
theorem subdiv_genusTotal : (Γ.subdiv e₀).genusTotal = Γ.genusTotal := by
  haveI : Nonempty V := ⟨Γ.src e₀⟩
  have h1 := (Γ.subdiv e₀).finrank_cycles_add_card
  have h2 := Γ.finrank_cycles_add_card
  rw [Fintype.card_option, Fintype.card_option] at h1
  have hf : Module.finrank ℝ (Γ.subdiv e₀).cycles = Module.finrank ℝ Γ.cycles := by omega
  simp only [genusTotal, hf, Fintype.sum_option]
  simp [subdiv]

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
