import RequestProject.Faltings.FinitePoissonNormalization
import RequestProject.Faltings.GreenSymmetry
import Mathlib.Tactic

/-!
# Faltings (2021), §5: the metrized dual graph, Poisson solutions, cycles

Graph layer of Faltings, *Arakelov geometry on degenerating curves*
(J. reine angew. Math. 771 (2021), 65–84).

A `GenusGraph` is a finite connected graph (loops and multi-edges allowed)
with vertex genera.  Edge lengths `s : E → ℝ` are kept separate so that
homogeneity in `s` can be stated.  The Laplacian is the repo's
`laplacian src dst s = d s⁻¹ dᵗ` (positive semidefinite), the paper's `Δ(s)`.

This file provides: the divergence map `d` as a linear map, the cycle space
`X = ker d = H₁(Γ, ℝ)`, a canonical Poisson solution `pot` for every charge of
total mass zero, and the fact that currents depend only on the charge.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degenerating.Graph

open ArithCoh.Faltings ArithCoh.Faltings.Degeneration
open ArithCoh.Parshin ArithCoh.Parshin.Envelope ArithCoh.Parshin.PrymCommonCover

/-- A finite connected graph with vertex genera `g_v ≥ 0` (the dual graph of
a semistable curve).  Loops and multiple edges are allowed. -/
structure GenusGraph (V E : Type*) where
  src : E → V
  dst : E → V
  genus : V → ℕ
  conn : ∀ v w, EdgeReachable src dst v w

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace GenusGraph

variable (Γ : GenusGraph V E)

/-- The boundary map `d : ℝ^E → ℝ^V` (outflow minus inflow). -/
def divLin : (E → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun x := divergence Γ.src Γ.dst x
  map_add' x y := by
    funext v
    simp only [divergence, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  map_smul' c x := by
    funext v
    simp only [divergence, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring

/-- The cycle space `X = H₁(Γ, ℝ) = ker d`. -/
def cycles : Submodule ℝ (E → ℝ) := LinearMap.ker Γ.divLin

theorem mem_cycles {x : E → ℝ} :
    x ∈ Γ.cycles ↔ ∀ v, divergence Γ.src Γ.dst x v = 0 := by
  simp only [cycles, LinearMap.mem_ker, divLin, LinearMap.coe_mk, AddHom.coe_mk]
  exact funext_iff

/-- Total divergence vanishes. -/
theorem sum_divergence (x : E → ℝ) : ∑ v, divergence Γ.src Γ.dst x v = 0 := by
  have h := sum_divergence_eq_cut Γ.src Γ.dst x (Finset.univ : Finset V)
  simpa [cutFlux] using h

/-- The `s`-inner product `⟨x, y⟩_s = Σ s_e x_e y_e` on `ℝ^E`. -/
def sInner (s x y : E → ℝ) : ℝ := ∑ e, s e * x e * y e

theorem sInner_self_nonneg {s : E → ℝ} (hs : ∀ e, 0 < s e) (x : E → ℝ) :
    0 ≤ sInner s x x :=
  Finset.sum_nonneg fun e _ => by
    rw [mul_assoc]; exact mul_nonneg (hs e).le (mul_self_nonneg _)

theorem eq_zero_of_sInner_self {s : E → ℝ} (hs : ∀ e, 0 < s e) {x : E → ℝ}
    (h : sInner s x x = 0) : x = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun e (_ : e ∈ Finset.univ) => by
    rw [mul_assoc]; exact mul_nonneg (hs e).le (mul_self_nonneg (x e))).mp h
  funext e
  have := h' e (Finset.mem_univ e)
  rw [mul_assoc] at this
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 (hs e).ne'
  · exact mul_self_eq_zero.mp h1

/-- Every charge of total mass zero is a Laplacian (connectedness used). -/
theorem exists_poisson {s : E → ℝ} (hs : ∀ e, 0 < s e) (ρ : V → ℝ)
    (hρ : ∑ v, ρ v = 0) : ∃ u : V → ℝ, ∀ v, laplacian Γ.src Γ.dst s u v = ρ v := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨a⟩⟩
  · exact ⟨0, fun v => (IsEmpty.false v).elim⟩
  refine ⟨weightedPotential ρ
    (fun p => finiteUnitPoissonPotential Γ.src Γ.dst s hs Γ.conn a p a), fun v => ?_⟩
  rw [laplacian_weighted]
  simp_rw [finiteUnitPoissonPotential_poisson]
  simp only [finiteUnitCharge, vertexCharge, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero]
  by_cases hv : v = a
  · subst hv; simp [hρ]
  · simp [hv]

open Classical in
/-- The canonical Poisson solution `pot s ρ` (any solution of `Δ(s) u = ρ`;
`0` if none exists). -/
def pot (s : E → ℝ) (ρ : V → ℝ) : V → ℝ :=
  if h : ∃ u : V → ℝ, ∀ v, laplacian Γ.src Γ.dst s u v = ρ v then h.choose else 0

theorem pot_spec {s : E → ℝ} (hs : ∀ e, 0 < s e) (ρ : V → ℝ) (hρ : ∑ v, ρ v = 0)
    (v : V) : laplacian Γ.src Γ.dst s (Γ.pot s ρ) v = ρ v := by
  have h := Γ.exists_poisson hs ρ hρ
  simp only [pot, dif_pos h]
  exact h.choose_spec v

/-- Two potentials with the same Laplacian have the same current. -/
theorem current_eq_of_laplacian_eq {s : E → ℝ} (hs : ∀ e, 0 < s e) (u u' : V → ℝ)
    (h : ∀ v, laplacian Γ.src Γ.dst s u v = laplacian Γ.src Γ.dst s u' v) :
    current Γ.src Γ.dst s u = current Γ.src Γ.dst s u' := by
  funext e
  exact congrFun (finitePoisson_same_current Γ.src Γ.dst s hs Γ.conn (Γ.src e) u u' h) e

/-- Two potentials with the same Laplacian differ by a constant. -/
theorem eq_add_const_of_laplacian_eq {s : E → ℝ} (hs : ∀ e, 0 < s e) (u u' : V → ℝ)
    (h : ∀ v, laplacian Γ.src Γ.dst s u v = laplacian Γ.src Γ.dst s u' v) (b : V) :
    ∃ c : ℝ, ∀ x, u x = u' x + c :=
  poisson_unique_mod_constants Γ.src Γ.dst s hs Γ.conn b u u' h

end GenusGraph

end ArithCoh.Faltings.Degenerating.Graph
