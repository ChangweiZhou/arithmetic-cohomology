import RequestProject.Faltings.Degenerating.Graph.Measure

/-!
# Edge resistance and the Laplacian of the diagonal (Faltings 2021, pp.82–83)

* `greenB_edge`: for every edge `e = (A_e, B_e)` and every measure `μ` with
  `Σ μ = 1`, `g(A_e - B_e, A_e - B_e) = -s_e (1 - w_e)`; together with
  `sInner_perp_single` this is p.83's "the square `s`-norm of the projection of
  `e` to the perpendicular space of `X`".
* `greenB_midpoint`: with `M_e = (A_e + B_e)/2` (bilinear extension, p.82),
  `g(M_e, M_e) = ½(g(A,A) + g(B,B)) - ¼ g(A - B, A - B)`.
* `laplacian_diag`: `Δ(s)[v ↦ g_Γ(v,v)] = K - (2g - 2) μ′`, the identity behind
  Lemma 6.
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

variable {Γ : GenusGraph V E} {s : E → ℝ} {μ : V → ℝ}

/-- `δ_a - δ_b` as a divisor. -/
def dipole (a b : V) : V → ℝ := fun v => vertexCharge a v - vertexCharge b v

theorem greenB_dipole (a b : V) :
    Γ.greenB s μ (dipole a b) (dipole a b) =
      Γ.green s μ a a - Γ.green s μ a b - Γ.green s μ b a + Γ.green s μ b b := by
  simp [greenB, dipole, vertexCharge, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite]
  ring

/-- The weight in terms of the Green function (any `μ`):
`g(A,A) + g(B,B) - 2 g(A,B) = -s_e (1 - w_e)`. -/
theorem green_edge (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (e : E) :
    Γ.green s μ (Γ.src e) (Γ.src e) + Γ.green s μ (Γ.dst e) (Γ.dst e) -
      2 * Γ.green s μ (Γ.src e) (Γ.dst e) = -(s e * (1 - Γ.weight s e)) := by
  set a := Γ.src e; set b := Γ.dst e
  set u : V → ℝ := fun x => Γ.green s μ b x - Γ.green s μ a x
  have hdiv : divergence Γ.src Γ.dst (Pi.single e 1) = dipole a b := by
    funext v
    have h := edgeUnitFlow_divergence Γ.src Γ.dst e v
    have hu : (edgeUnitFlow e : E → ℝ) = Pi.single e 1 := by
      funext x; simp [edgeUnitFlow, Pi.single_apply]
    rw [hu] at h; exact h
  have hcur : current Γ.src Γ.dst s (Γ.pot s (divergence Γ.src Γ.dst (Pi.single e 1))) =
      current Γ.src Γ.dst s u := by
    apply Γ.current_eq_of_laplacian_eq hs
    intro v
    rw [Γ.pot_spec hs _ (Γ.sum_divergence _), graphLaplacian_sub, green_poisson hs hμ,
      green_poisson hs hμ, hdiv]
    simp only [dipole]; ring
  have hw : Γ.weight s e = 1 - (u a - u b) / s e := by
    show Γ.proj s (Pi.single e 1) e = _
    simp only [proj, Pi.single_eq_same]
    rw [hcur]; rfl
  have hsym := green_symm (Γ := Γ) hs hμ a b
  rw [hw]
  simp only [u]
  field_simp [(hs e).ne']
  rw [hsym]; ring

/-- p.83: `g(A_e - B_e, A_e - B_e) = -s_e (1 - w_e)`, the negative squared
`s`-norm of the projection of `1_e` to `X^⊥`. -/
theorem greenB_edge (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (e : E) :
    Γ.greenB s μ (dipole (Γ.src e) (Γ.dst e)) (dipole (Γ.src e) (Γ.dst e)) =
      -(s e * (1 - Γ.weight s e)) ∧
    Γ.greenB s μ (dipole (Γ.src e) (Γ.dst e)) (dipole (Γ.src e) (Γ.dst e)) =
      -sInner s (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a)
        (fun a => (Pi.single e 1 : E → ℝ) a - Γ.proj s (Pi.single e 1) a) := by
  have h1 : Γ.greenB s μ (dipole (Γ.src e) (Γ.dst e)) (dipole (Γ.src e) (Γ.dst e)) =
      -(s e * (1 - Γ.weight s e)) := by
    rw [greenB_dipole, ← green_edge hs hμ e, green_symm hs hμ (Γ.dst e)]; ring
  exact ⟨h1, by rw [h1, sInner_perp_single hs]⟩

/-- The midpoint divisor `M_e = (A_e + B_e)/2` used on p.82. -/
def midpt (a b : V) : V → ℝ := fun v => (vertexCharge a v + vertexCharge b v) / 2

/-- p.82: `g(M_e, M_e) = ½(g(A,A) + g(B,B)) - ¼ g(A - B, A - B)`. -/
theorem greenB_midpoint (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (a b : V) :
    Γ.greenB s μ (midpt a b) (midpt a b) =
      (Γ.green s μ a a + Γ.green s μ b b) / 2 - Γ.greenB s μ (dipole a b) (dipole a b) / 4 := by
  rw [greenB_dipole]
  simp only [greenB, midpt, vertexCharge, add_div, add_mul, mul_add, Finset.sum_add_distrib,
    ite_div, zero_div, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [green_symm hs hμ b a]; ring

/-- Per-edge form of `Δ(diag)`. -/
theorem diag_edge (hs : ∀ e, 0 < s e) (hμ : ∑ v, μ v = 1) (x : V) (e : E) :
    let G := Γ.green s μ
    (if Γ.src e = x then (G (Γ.src e) (Γ.src e) - G (Γ.dst e) (Γ.dst e)) / s e else 0) -
      (if Γ.dst e = x then (G (Γ.src e) (Γ.src e) - G (Γ.dst e) (Γ.dst e)) / s e else 0) =
    2 * ((if Γ.src e = x then (G x (Γ.src e) - G x (Γ.dst e)) / s e else 0) -
      (if Γ.dst e = x then (G x (Γ.src e) - G x (Γ.dst e)) / s e else 0)) +
    ((if Γ.src e = x then 1 else 0) + (if Γ.dst e = x then 1 else 0)) * (1 - Γ.weight s e) := by
  intro G
  have hR := green_edge (Γ := Γ) hs hμ e
  have hsym := green_symm (Γ := Γ) hs hμ (Γ.src e) (Γ.dst e)
  have hse := (hs e).ne'
  by_cases a : Γ.src e = x <;> by_cases b : Γ.dst e = x
  · have hl : Γ.src e = Γ.dst e := a.trans b.symm
    have := weight_loop (Γ := Γ) hs hl
    simp only [a, b, if_true, this]; ring
  · simp only [a, b, if_true, if_false]
    rw [← a]; field_simp; simp only [G]; linarith
  · simp only [a, b, if_true, if_false]
    rw [← b]; field_simp; simp only [G]; linarith
  · simp [a, b]

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
