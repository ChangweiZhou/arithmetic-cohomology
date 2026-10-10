import RequestProject.Parshin.Envelope.GraphEnergy
import Mathlib.Tactic

/-!
# Common weighted-graph calculus for the two Faltings papers

In Faltings (1984), Theorem 4(a), a reducible finite fibre has a negative
semidefinite intersection matrix. In Faltings (2021), Sections 4-5, the
same incidence operator with reciprocal edge lengths is the graph
Laplacian governing the degenerating Green function.

This file proves facts about an *actual finite oriented weighted graph*.
It does NOT identify the graph form with the geometric intersection form
of an arithmetic surface or construct the analytic Green function.
Loops and parallel edges are allowed.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings

open ArithCoh.Parshin.Envelope

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- A graph-model vertical intersection form, with the negative
Dirichlet-energy sign convention of Faltings (1984), Theorem 4(a). -/
def verticalIntersection (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) : ℝ :=
  -(∑ e : E, gradient src dst u e * gradient src dst v e / length e)

theorem verticalIntersection_symm (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) :
    verticalIntersection src dst length u v =
      verticalIntersection src dst length v u := by
  unfold verticalIntersection
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem verticalIntersection_add_right (src dst : E → V) (length : E → ℝ)
    (u v w : V → ℝ) :
    verticalIntersection src dst length u (fun x => v x + w x) =
      verticalIntersection src dst length u v +
        verticalIntersection src dst length u w := by
  have hs :
      (∑ e : E, gradient src dst u e *
          gradient src dst (fun x => v x + w x) e / length e) =
        (∑ e : E, gradient src dst u e * gradient src dst v e / length e) +
        (∑ e : E, gradient src dst u e * gradient src dst w e / length e) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold gradient
    ring
  unfold verticalIntersection
  rw [hs]
  ring

theorem verticalIntersection_add_left (src dst : E → V) (length : E → ℝ)
    (u v w : V → ℝ) :
    verticalIntersection src dst length (fun x => u x + v x) w =
      verticalIntersection src dst length u w +
        verticalIntersection src dst length v w := by
  rw [verticalIntersection_symm]
  rw [verticalIntersection_add_right]
  rw [verticalIntersection_symm src dst length w u,
    verticalIntersection_symm src dst length w v]

/-- Exact identification of the diagonal intersection pairing with
negative electrical energy. -/
theorem verticalIntersection_self (src dst : E → V) (length : E → ℝ)
    (u : V → ℝ) :
    verticalIntersection src dst length u u =
      -potentialEnergy src dst length u := by
  simp only [verticalIntersection, potentialEnergy, pow_two]

/-- Negative semidefiniteness of the graph-model intersection pairing.
No Hodge-index theorem for the actual arithmetic surface is assumed. -/
theorem verticalIntersection_nonpos (src dst : E → V) (length : E → ℝ)
    (hlength : ∀ e, 0 < length e) (u : V → ℝ) :
    verticalIntersection src dst length u u ≤ 0 := by
  rw [verticalIntersection_self]
  apply neg_nonpos.mpr
  unfold potentialEnergy
  exact Finset.sum_nonneg (fun e _ =>
    div_nonneg (sq_nonneg _) (le_of_lt (hlength e)))

/-- Vanishing of the intersection square forces all incident vertex
coefficients to agree. This is the nontrivial equality-case calculation
behind the fibre kernel in Faltings (1984), Theorem 4(a). -/
theorem verticalIntersection_eq_zero_iff
    (src dst : E → V) (length : E → ℝ)
    (hlength : ∀ e, 0 < length e) (u : V → ℝ) :
    verticalIntersection src dst length u u = 0 ↔
      ∀ e : E, u (src e) = u (dst e) := by
  constructor
  · intro h
    rw [verticalIntersection_self] at h
    have hp : potentialEnergy src dst length u = 0 := neg_eq_zero.mp h
    have hc : flowEnergy length (current src dst length u) = 0 := by
      rw [energy_current src dst length (fun e => ne_of_gt (hlength e))]
      exact hp
    have hs := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e (_ : e ∈ Finset.univ) =>
        mul_nonneg (le_of_lt (hlength e))
          (sq_nonneg (current src dst length u e)))).mp
      (show (∑ e : E, length e * (current src dst length u e) ^ 2) = 0
        from hc)
    intro e
    have he := hs e (Finset.mem_univ e)
    have hcur : current src dst length u e = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt (hlength e)))
    have hdiff : u (src e) - u (dst e) = 0 := by
      have h := congrArg (fun x : ℝ => x * length e) hcur
      simpa [current, gradient, ne_of_gt (hlength e)] using h
    exact sub_eq_zero.mp hdiff
  · intro h
    have hp : potentialEnergy src dst length u = 0 := by
      unfold potentialEnergy
      apply Finset.sum_eq_zero
      intro e _
      simp [gradient, h e]
    rw [verticalIntersection_self, hp]
    simp

/-- Pairing with a constant fibre is zero; no connectedness assumption is
required and loop edges contribute zero automatically. -/
theorem verticalIntersection_const_right (src dst : E → V)
    (length : E → ℝ) (u : V → ℝ) (c : ℝ) :
    verticalIntersection src dst length u (fun _ => c) = 0 := by
  simp [verticalIntersection, gradient]

theorem verticalIntersection_const_left (src dst : E → V)
    (length : E → ℝ) (u : V → ℝ) (c : ℝ) :
    verticalIntersection src dst length (fun _ => c) u = 0 := by
  rw [verticalIntersection_symm]
  exact verticalIntersection_const_right src dst length u c

/-- The positive Laplacian in Faltings (2021) and the negative intersection
pairing in Faltings (1984) are exactly opposite on diagonal forms. -/
theorem laplacian_pairing_eq_neg_verticalIntersection
    (src dst : E → V) (length : E → ℝ)
    (hlength : ∀ e, 0 < length e) (u : V → ℝ) :
    (∑ v : V, u v * laplacian src dst length u v) =
      -verticalIntersection src dst length u u := by
  rw [verticalIntersection_self, neg_neg]
  exact (laplacian_energy src dst length
    (fun e => ne_of_gt (hlength e)) u).symm

end ArithCoh.Faltings
