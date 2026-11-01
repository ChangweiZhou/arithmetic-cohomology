/-
Faltings, "Arakelov geometry on degenerating curves" (Crelle 771 (2021), 65–84),
§5 "Estimates of harmonic functions": basic setup.

We formalize the degeneration dual graph, the s-weighted inner product
⟨x,y⟩_s = Σ_e s_e x_e y_e on ℝ^E (Lemma 2), the graph Laplacian Δ(s),
uniform-in-s boundedness, and the interpolation/correction functions
(Lemma 4, Proposition 5). The pure linear-algebra consequences
(Lemma 2, Corollary 3) are proved in HarmonicEstimates_Lemma1.lean;
the analytic statements (Lemma 4, Proposition 5, Lemma 6) in
HarmonicEstimates_Lemma2.lean.
-/
import Mathlib

namespace FaltingsDegen

/-- Dual graph of the semistable degeneration: vertices = components C_v,
    edges = annuli (nodes) with parameters s_e > 0. -/
structure DegGraph where
  V : Type
  [fintypeV : Fintype V]
  [decV : DecidableEq V]
  E : ℕ
  src tgt : Fin E → V

attribute [instance] DegGraph.fintypeV DegGraph.decV

/-- The s-weighted inner product on ℝ^E (Lemma 2). -/
noncomputable def sInner {n : ℕ} (s x y : Fin n → ℝ) : ℝ :=
  ∑ e, s e * x e * y e

theorem sInner_add_left {n : ℕ} (s x₁ x₂ y : Fin n → ℝ) :
    sInner s (x₁ + x₂) y = sInner s x₁ y + sInner s x₂ y := by
  simp [sInner, Finset.sum_add_distrib, add_mul, Pi.add_apply]

theorem sInner_nonneg {n : ℕ} (s x : Fin n → ℝ) (hs : ∀ e, 0 ≤ s e) :
    0 ≤ sInner s x x :=
  Finset.sum_nonneg fun e _ => mul_nonneg (hs e) (mul_self_nonneg _)

/-- Coboundary dᵗ: (dᵗ φ)(e) = φ(tgt e) − φ(src e). -/
noncomputable def coboundary (G : DegGraph) (φ : G.V → ℝ) : Fin G.E → ℝ :=
  fun e => φ (G.tgt e) - φ (G.src e)

/-- Boundary d: (d ω)(v) = Σ_{tgt=e} ω_e − Σ_{src=e} ω_e. -/
noncomputable def boundary (G : DegGraph) (ω : Fin G.E → ℝ) : G.V → ℝ :=
  fun v => (∑ e : Fin G.E, if G.tgt e = v then ω e else 0)
         - (∑ e : Fin G.E, if G.src e = v then ω e else 0)

/-- Graph Laplacian Δ(s) = d s⁻¹ dᵗ on ℝ^V (used for g_Γ and Lemma 6). -/
noncomputable def graphLaplacian (G : DegGraph) (s : Fin G.E → ℝ) (φ : G.V → ℝ) :
    G.V → ℝ :=
  boundary G (fun e => (s e)⁻¹ * coboundary G φ e)

/-- "Up to uniformly (in s) bounded functions": the paper's ubiquitous
    notion — a quantity depending on s is O(1) as s varies over (0,∞)^E. -/
def IsUniformlyBounded {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ C, ∀ s : Fin n → ℝ, (∀ e, 0 < s e) → |f s| ≤ C

/-- Correction to linear interpolation on an annulus (Lemma 4):
    at log-coordinate q, with P at log-coordinate r, add
    min(q(1−r), (1−q)r) · s_e. -/
noncomputable def interpCorrection (r q : ℝ) : ℝ :=
  min (q * (1 - r)) ((1 - q) * r)

/-- Linear interpolation of vertex values hA, hB at log-coordinate q. -/
noncomputable def linearInterp (hA hB q : ℝ) : ℝ :=
  (1 - q) * hA + q * hB

end FaltingsDegen
