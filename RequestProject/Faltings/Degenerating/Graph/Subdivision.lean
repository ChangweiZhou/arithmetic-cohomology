import RequestProject.Faltings.Degenerating.Graph.Lemma6

/-!
# Subdividing an edge at its midpoint (Faltings 2021, p.79 Remark, pp.82–83)

`Γ.subdiv e₀` replaces the edge `e₀ : A → B` (length `s_{e₀}`) by `A → M`
(the edge `some e₀`) and `M → B` (the edge `none`), each of length
`s_{e₀}/2`; the new vertex `M = none` has genus `0`.  Here: the graph and its
lengths, connectivity, and how the Laplacian acts on the linear
interpolation `ext φ` (`φ(M) := (φ(A)+φ(B))/2`) and on the tent `τ`
(`τ(M) = -s_{e₀}/4`, `0` elsewhere).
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

variable (Γ : GenusGraph V E) (e₀ : E)

def sdSrc : Option E → Option V
  | none => none
  | some e => some (Γ.src e)

def sdDst : Option E → Option V
  | none => some (Γ.dst e₀)
  | some e => if e = e₀ then none else some (Γ.dst e)

/-- Lengths on the subdivided graph. -/
def sdLen (s : E → ℝ) : Option E → ℝ
  | none => s e₀ / 2
  | some e => if e = e₀ then s e₀ / 2 else s e

theorem sd_reach_edge (e : E) :
    EdgeReachable (Γ.sdSrc) (Γ.sdDst e₀) (some (Γ.src e)) (some (Γ.dst e)) := by
  by_cases h : e = e₀
  · subst h
    have h1 : EdgeReachable (Γ.sdSrc) (Γ.sdDst e) (some (Γ.src e)) none := by
      have := EdgeReachable.edge (src := Γ.sdSrc) (dst := Γ.sdDst e) (some e)
      simpa [sdSrc, sdDst] using this
    have h2 : EdgeReachable (Γ.sdSrc) (Γ.sdDst e) none (some (Γ.dst e)) := by
      have := EdgeReachable.edge (src := Γ.sdSrc) (dst := Γ.sdDst e) none
      simpa [sdSrc, sdDst] using this
    exact h1.trans h2
  · have := EdgeReachable.edge (src := Γ.sdSrc) (dst := Γ.sdDst e₀) (some e)
    simpa [sdSrc, sdDst, h] using this

theorem sd_reach_some {v w : V} (h : EdgeReachable Γ.src Γ.dst v w) :
    EdgeReachable (Γ.sdSrc) (Γ.sdDst e₀) (some v) (some w) := by
  induction h with
  | refl v => exact .refl _
  | edge e => exact Γ.sd_reach_edge e₀ e
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The subdivided graph. -/
def subdiv : GenusGraph (Option V) (Option E) where
  src := Γ.sdSrc
  dst := Γ.sdDst e₀
  genus := fun v => match v with | none => 0 | some v => Γ.genus v
  conn := by
    have hM : EdgeReachable (Γ.sdSrc) (Γ.sdDst e₀) none (some (Γ.dst e₀)) := by
      have := EdgeReachable.edge (src := Γ.sdSrc) (dst := Γ.sdDst e₀) none
      simpa [sdSrc, sdDst] using this
    have hall : ∀ v, EdgeReachable (Γ.sdSrc) (Γ.sdDst e₀) v (some (Γ.dst e₀)) := by
      rintro (_ | v)
      · exact hM
      · exact Γ.sd_reach_some e₀ (Γ.conn v (Γ.dst e₀))
    exact fun v w => (hall v).trans (hall w).symm

/-- Linear interpolation of a vertex function to the midpoint. -/
def ext (φ : V → ℝ) : Option V → ℝ
  | none => (φ (Γ.src e₀) + φ (Γ.dst e₀)) / 2
  | some v => φ v

/-- The tent at the midpoint. -/
def tent (s : E → ℝ) : Option V → ℝ
  | none => -(s e₀ / 4)
  | some _ => 0

variable {Γ e₀} {s : E → ℝ}

/-- Laplacian of the interpolation: unchanged at old vertices, `0` at `M`. -/
theorem lap_ext (hs : ∀ e, 0 < s e) (φ : V → ℝ) :
    (∀ v, laplacian (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some v) =
      laplacian Γ.src Γ.dst s φ v) ∧
    laplacian (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) none = 0 := by
  have h0 := (hs e₀).ne'
  set c₀ := (φ (Γ.src e₀) - φ (Γ.dst e₀)) / s e₀
  have hn : current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) none = c₀ := by
    simp only [current, gradient, subdiv, sdSrc, sdDst, sdLen, ext, c₀]; field_simp; ring
  have hs0 : current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some e₀) =
      c₀ := by
    simp only [current, gradient, subdiv, sdSrc, sdDst, sdLen, ext, c₀, if_true]
    field_simp; ring
  have hse : ∀ e, e ≠ e₀ → current (Γ.subdiv e₀).src (Γ.subdiv e₀).dst (sdLen e₀ s)
      (Γ.ext e₀ φ) (some e) = current Γ.src Γ.dst s φ e := by
    intro e he
    simp [current, gradient, subdiv, sdSrc, sdDst, sdLen, ext, he]
  constructor
  · intro v
    simp only [laplacian, divergence, Fintype.sum_option]
    rw [hn]
    have : ∀ e, ((if (Γ.subdiv e₀).src (some e) = some v then current (Γ.subdiv e₀).src
        (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some e) else 0) -
        (if (Γ.subdiv e₀).dst (some e) = some v then current (Γ.subdiv e₀).src
        (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some e) else 0)) =
        ((if Γ.src e = v then current Γ.src Γ.dst s φ e else 0) -
          (if Γ.dst e = v then current Γ.src Γ.dst s φ e else 0)) +
        (if e = e₀ then (if Γ.dst e₀ = v then c₀ else 0) else 0) := by
      intro e
      by_cases he : e = e₀
      · subst he
        rw [hs0]
        simp [subdiv, sdSrc, sdDst, current, gradient, c₀]
      · rw [hse e he]; simp [subdiv, sdSrc, sdDst, he]
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_add_distrib]
    simp [subdiv, sdSrc, sdDst]
  · simp only [laplacian, divergence, Fintype.sum_option]
    rw [hn]
    have : ∀ e, ((if (Γ.subdiv e₀).src (some e) = none then current (Γ.subdiv e₀).src
        (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some e) else 0) -
        (if (Γ.subdiv e₀).dst (some e) = none then current (Γ.subdiv e₀).src
        (Γ.subdiv e₀).dst (sdLen e₀ s) (Γ.ext e₀ φ) (some e) else 0)) =
        -(if e = e₀ then c₀ else 0) := by
      intro e
      by_cases he : e = e₀
      · subst he; rw [hs0]; simp [subdiv, sdSrc, sdDst]
      · simp [subdiv, sdSrc, sdDst, he]
    rw [Finset.sum_congr rfl fun e _ => this e]
    simp [subdiv, sdSrc, sdDst]

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
