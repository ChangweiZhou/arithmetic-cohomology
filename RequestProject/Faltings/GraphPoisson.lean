import RequestProject.Faltings.SharedGraph
import Mathlib.Tactic

/-!
# Faltings 2021, Section 5: uniqueness of the finite graph Poisson potential

The graph potential solving d s^{-1} d^t phi = charge is unique modulo
constants on a connected graph; imposing zero mean for a probability
measure fixes the constant. These are *proved* from the actual
incidence Laplacian and energy positivity, and apply with loops and
parallel edges.

This is the graph Poisson statement; the corresponding harmonic
function on a degenerating Riemann surface is still open.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

open ArithCoh.Faltings
open ArithCoh.Parshin
open ArithCoh.Parshin.Envelope

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The electrical current is linear under subtraction of vertex
potentials even when the edge lengths vary independently. -/
theorem current_sub (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) :
    current src dst length (fun x => u x - v x) =
      fun e => current src dst length u e - current src dst length v e := by
  funext e
  unfold current gradient
  ring

/-- The actual graph Laplacian is linear in the vertex potential. -/
theorem graphLaplacian_sub (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) (x : V) :
    laplacian src dst length (fun z => u z - v z) x =
      laplacian src dst length u x - laplacian src dst length v x := by
  calc
    _ = divergence src dst
          (current src dst length (fun z => u z - v z)) x := rfl
    _ = divergence src dst (fun e =>
          current src dst length u e - current src dst length v e) x := by
          rw [current_sub]
    _ = divergence src dst (current src dst length u) x -
          divergence src dst (current src dst length v) x :=
          divergence_sub src dst _ _ x
    _ = _ := rfl

/-- If two actual graph potentials have the same Poisson charge, their
difference is a constant, with no linear-solver hypothesis. -/
theorem poisson_unique_mod_constants
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ x y, EdgeReachable src dst x y)
    (base : V) (u v : V → ℝ)
    (hPoisson : ∀ x, laplacian src dst length u x =
      laplacian src dst length v x) :
    ∃ c : ℝ, ∀ x, u x = v x + c := by
  let w : V → ℝ := fun x => u x - v x
  have hZero : ∀ x, laplacian src dst length w x = 0 := by
    intro x
    rw [graphLaplacian_sub]
    exact sub_eq_zero.mpr (hPoisson x)
  have hEnergy : potentialEnergy src dst length w = 0 := by
    rw [laplacian_energy src dst length (fun e => ne_of_gt (hLength e))]
    apply Finset.sum_eq_zero
    intro x _
    rw [hZero x, mul_zero]
  have hIntersection : verticalIntersection src dst length w w = 0 := by
    rw [verticalIntersection_self, hEnergy]
    ring
  obtain ⟨c, hc⟩ :=
    (verticalIntersection_eq_zero_iff_constant
      src dst length hLength hConnected base w).mp hIntersection
  refine ⟨c, ?_⟩
  intro x
  have hx := hc x
  dsimp [w] at hx
  linarith

/-- The probability-mass normalization removes the constant ambiguity,
so the graph Green potential is unique once the Poisson equation and
mean-zero condition are proved. -/
theorem poisson_unique_of_mean_zero
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (hConnected : ∀ x y, EdgeReachable src dst x y)
    (base : V) (mu : V → ℝ)
    (hMass : ∑ x : V, mu x = 1)
    (u v : V → ℝ)
    (hPoisson : ∀ x, laplacian src dst length u x =
      laplacian src dst length v x)
    (hMeanU : ∑ x : V, mu x * u x = 0)
    (hMeanV : ∑ x : V, mu x * v x = 0) :
    u = v := by
  obtain ⟨c, hc⟩ :=
    poisson_unique_mod_constants src dst length hLength hConnected base u v hPoisson
  have hZeroSum :
      (∑ x : V, mu x * (u x - v x)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, hMeanU, hMeanV, sub_self]
  have hSumC :
      (∑ x : V, mu x * (u x - v x)) = c := by
    calc
      _ = ∑ x : V, mu x * c := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hc x]
        ring
      _ = (∑ x : V, mu x) * c := by rw [← Finset.sum_mul]
      _ = c := by rw [hMass]; ring
  have hc0 : c = 0 := by linarith
  funext x
  simpa [hc0] using hc x

end ArithCoh.Faltings.Degeneration
