import RequestProject.Faltings.Degenerating.Graph.Subdivision

/-!
# Green function and weights of the subdivided graph (Faltings 2021, pp.79, 82–83)

Push a measure `μ` on `Γ` forward to `Γ' = Γ.subdiv e₀` (mass `0` at the
midpoint `M`).  Then (`subdiv_green_old`, `subdiv_green_mid_old`,
`subdiv_green_mid`):

* `g'(P,Q) = g(P,Q)` for old vertices;
* `g'(M,Q) = ½(g(A,Q) + g(B,Q))`;
* `g'(M,M) = ½(g(A,A) + g(B,B)) - ¼ g(A-B,A-B) - s_{e₀}/4`
  `= ½(g(A,A) + g(B,B)) - s_{e₀} w_{e₀}/4`.

So the p.82 value `g_Γ(M_e,M_e) = ½(g(A,A)+g(B,B)) - ¼g(A-B,A-B)` is the
bilinear midpoint `(A+B)/2` on `Γ` (`greenB_midpoint`); the actual midpoint
vertex of `Γ'` differs from it by p.79's "subtract `s_e/4`".  The subdivided
edges carry weight `w_{e₀}/2` each, other weights are unchanged
(`subdiv_weight`), and the genus is unchanged (`subdiv_genusTotal`).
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

variable {Γ : GenusGraph V E} {e₀ : E} {s : E → ℝ} {μ : V → ℝ}

/-- Push-forward of `μ` (no mass at `M`). -/
def muExt (μ : V → ℝ) : Option V → ℝ
  | none => 0
  | some v => μ v

theorem lap_tent (hs : ∀ e, 0 < s e) :
    (∀ v, laplacian (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (tent (V := V) e₀ s) (some v) =
      midpt (Γ.src e₀) (Γ.dst e₀) v) ∧
    laplacian (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (tent (V := V) e₀ s) none = -1 := by
  have h0 := (hs e₀).ne'
  have hn : current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (tent (V := V) e₀ s) none =
      -(1/2) := by
    simp only [current, gradient, subdiv, sdSrc, sdDst, sdLen, tent]; field_simp; ring
  have hs0 : current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (tent (V := V) e₀ s) (some e₀) =
      1/2 := by
    simp only [current, gradient, subdiv, sdSrc, sdDst, sdLen, tent, if_true]; field_simp; ring
  have hse : ∀ e, e ≠ e₀ → current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s)
      (tent (V := V) e₀ s) (some e) = 0 := by
    intro e he; simp [current, gradient, subdiv, sdSrc, sdDst, tent, he]
  have hsum : ∀ x : Option V, ∑ e : E, ((if (Γ.subdiv e₀).src (some e) = x then current
      (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (tent (V := V) e₀ s) (some e) else 0) -
      (if (Γ.subdiv e₀).dst (some e) = x then current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst
        (sdLen e₀ s) (tent (V := V) e₀ s) (some e) else 0)) =
      (if some (Γ.src e₀) = x then 1/2 else 0) - (if none = x then 1/2 else 0) := by
    intro x
    rw [Finset.sum_eq_single e₀ (fun e _ he => by rw [hse e he]; simp) (by simp), hs0]
    simp [subdiv, sdSrc, sdDst]
  refine ⟨fun v => ?_, ?_⟩
  · simp only [laplacian, divergence, Fintype.sum_option]
    rw [hn, hsum]
    simp only [subdiv, sdSrc, sdDst, midpt, vertexCharge, Option.some.injEq, reduceCtorEq,
      if_false]
    rcases eq_or_ne (Γ.src e₀) v with rfl | ha
    · rcases eq_or_ne (Γ.dst e₀) (Γ.src e₀) with hb | hb
      · simp [hb]; ring
      · simp [hb, hb.symm]
    · rcases eq_or_ne (Γ.dst e₀) v with rfl | hb
      · simp [ha, ha.symm]
      · simp [ha, hb, ha.symm, hb.symm]
  · simp only [laplacian, divergence, Fintype.sum_option]
    rw [hn, hsum]
    simp [subdiv, sdSrc, sdDst]; ring

theorem muExt_sum (hμ : ∑ v, μ v = 1) : ∑ v, muExt μ v = 1 := by
  simp [Fintype.sum_option, muExt, hμ]

theorem sdLen_pos (hs : ∀ e, 0 < s e) : ∀ e, 0 < sdLen e₀ s e := by
  rintro (_ | e)
  · simp only [sdLen]; linarith [hs e₀]
  · simp only [sdLen]; split_ifs <;> linarith [hs e₀, hs e]

/-- Old-vertex rows of the subdivided Green function. -/
theorem subdiv_green_old (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (p : V) :
    (Γ.subdiv e₀).green (sdLen e₀ s) (muExt μ) (some p) = Γ.ext e₀ (Γ.green s μ p) := by
  have hs' := sdLen_pos (e₀ := e₀) hs
  refine (green_unique hs' (muExt_sum hμ) _ _ (fun x => ?_) ?_).symm
  · rcases x with _ | v
    · rw [(lap_ext hs _).2]; simp [muExt, vertexCharge]
    · rw [(lap_ext hs _).1, green_poisson hs hμ]; simp [muExt, vertexCharge]
  · simp [Fintype.sum_option, muExt, ext, green_mean hμ p]

/-- The midpoint row: `g'(M,·) = ext(½(g(A,·) + g(B,·))) + τ`. -/
theorem subdiv_green_mid_row (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) :
    (Γ.subdiv e₀).green (sdLen e₀ s) (muExt μ) none = fun y =>
      Γ.ext e₀ (fun q => 1 / 2 * (Γ.green s μ (Γ.src e₀) q + Γ.green s μ (Γ.dst e₀) q)) y +
        tent e₀ s y := by
  have hs' := sdLen_pos (e₀ := e₀) hs
  refine (green_unique hs' (muExt_sum hμ) _ _ (fun x => ?_) ?_).symm
  · rw [finiteLaplacian_add]
    rcases x with _ | v
    · rw [(lap_ext hs _).2, (lap_tent hs).2]; simp [muExt, vertexCharge]
    · rw [(lap_ext hs _).1, (lap_tent hs).1, laplacian_scalar, finiteLaplacian_add,
        green_poisson hs hμ, green_poisson hs hμ]
      simp only [muExt, vertexCharge, midpt, reduceCtorEq, if_false]; ring
  · simp only [Fintype.sum_option, muExt, ext, tent, zero_mul, zero_add, mul_add,
      mul_left_comm _ (1 / 2 : ℝ), ← Finset.mul_sum, Finset.sum_add_distrib, green_mean hμ]
    simp

/-- `g'(M, M) = ½(g(A,A) + g(B,B)) - ¼ g(A-B, A-B) - s_{e₀}/4`. -/
theorem subdiv_green_mid (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) :
    (Γ.subdiv e₀).green (sdLen e₀ s) (muExt μ) none none =
      (Γ.green s μ (Γ.src e₀) (Γ.src e₀) + Γ.green s μ (Γ.dst e₀) (Γ.dst e₀)) / 2 -
        Γ.greenB s μ (dipole (Γ.src e₀) (Γ.dst e₀)) (dipole (Γ.src e₀) (Γ.dst e₀)) / 4 -
        s e₀ / 4 := by
  rw [subdiv_green_mid_row hs hμ, greenB_dipole, green_symm hs hμ (Γ.dst e₀)]
  simp only [ext, tent]; ring

/-- Same, via `g(A-B,A-B) = -s(1-w)`: `g'(M,M) = ½(g(A,A)+g(B,B)) - s_{e₀} w_{e₀}/4`. -/
theorem subdiv_green_mid' (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) :
    (Γ.subdiv e₀).green (sdLen e₀ s) (muExt μ) none none =
      (Γ.green s μ (Γ.src e₀) (Γ.src e₀) + Γ.green s μ (Γ.dst e₀) (Γ.dst e₀)) / 2 -
        s e₀ * Γ.weight s e₀ / 4 := by
  rw [subdiv_green_mid hs hμ, (greenB_edge hs hμ e₀).1]; ring

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
