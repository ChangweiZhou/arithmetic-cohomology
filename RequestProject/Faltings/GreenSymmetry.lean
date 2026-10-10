import RequestProject.Faltings.SharedGraph
import Mathlib.Tactic

/-!
# Faltings 2021, Section 5: graph Green reciprocity and diagonal sign

On an *actual finite weighted graph*, the Green potential is specified by
the Poisson equation Delta G(p,-)=mu-delta_p and mu-mean zero.
This file derives the energy pairing, symmetry G(p,q)=G(q,p), and
the exact identity -G(p,p)=DirichletEnergy(G(p,-)) >= 0.

No symmetry or sign condition is supplied as an input. This does not
construct the analytic Arakelov Green function of a smooth complex curve.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

open ArithCoh.Parshin
open ArithCoh.Parshin.Envelope

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- Polarized Dirichlet pairing on an oriented finite network.
Parallel edges and loops are permitted. -/
def graphEnergyPairing (src dst : E → V) (length : E → ℝ)
    (u v : V → ℝ) : ℝ :=
  ∑ e : E, gradient src dst u e * gradient src dst v e / length e

/-- Actual discrete Green's identity, derived from incidence summation
by parts. No formal adjointness axiom is imported. -/
theorem graphEnergyPairing_green (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, length e ≠ 0) (u v : V → ℝ) :
    graphEnergyPairing src dst length u v =
      ∑ x : V, u x * laplacian src dst length v x := by
  rw [show graphEnergyPairing src dst length u v =
      ∑ e : E, length e * current src dst length u e *
        current src dst length v e from ?_]
  · exact weighted_pairing src dst length hLength u
      (current src dst length v)
  · unfold graphEnergyPairing
    apply Finset.sum_congr rfl
    intro e _
    unfold current
    field_simp [hLength e]

theorem graphEnergyPairing_symm (src dst : E → V)
    (length : E → ℝ) (u v : V → ℝ) :
    graphEnergyPairing src dst length u v =
      graphEnergyPairing src dst length v u := by
  unfold graphEnergyPairing
  apply Finset.sum_congr rfl
  intro e _
  ring

/-- The weighted Laplacian is self-adjoint on real potentials. -/
theorem graphLaplacian_selfAdjoint (src dst : E → V)
    (length : E → ℝ) (hLength : ∀ e, length e ≠ 0)
    (u v : V → ℝ) :
    (∑ x : V, u x * laplacian src dst length v x) =
      ∑ x : V, v x * laplacian src dst length u x := by
  calc
    _ = graphEnergyPairing src dst length u v :=
      (graphEnergyPairing_green src dst length hLength u v).symm
    _ = graphEnergyPairing src dst length v u :=
      graphEnergyPairing_symm src dst length u v
    _ = _ := graphEnergyPairing_green src dst length hLength v u

private theorem pointCharge_pairing (u : V → ℝ) (p : V) :
    (∑ x : V, u x * (if x = p then 1 else 0)) = u p := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  simp

/-- Actual Green energy equals the negative diagonal value. Neither
positive definiteness nor the negative-diagonal conclusion is assumed. -/
theorem graphGreen_diagonal_energy (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, length e ≠ 0) (mu : V → ℝ)
    (G : V → V → ℝ) (p : V)
    (hPoisson : ∀ x, laplacian src dst length (G p) x =
      mu x - (if x = p then 1 else 0))
    (hMean : ∑ x : V, mu x * G p x = 0) :
    potentialEnergy src dst length (G p) = -(G p p) := by
  rw [laplacian_energy src dst length hLength]
  calc
    (∑ x : V, G p x * laplacian src dst length (G p) x) =
        ∑ x : V, G p x * (mu x - (if x = p then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hPoisson x]
    _ = (∑ x : V, G p x * mu x) -
        (∑ x : V, G p x * (if x = p then 1 else 0)) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    _ = -(G p p) := by
      have hswap : (∑ x : V, G p x * mu x) =
          ∑ x : V, mu x * G p x := by
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hswap, hMean, pointCharge_pairing]
      ring

/-- The diagonal of a mean-normalized graph Green kernel is nonpositive.
This is the general counterpart of the explicit separating-node example. -/
theorem graphGreen_diagonal_nonpos (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e) (mu : V → ℝ)
    (G : V → V → ℝ) (p : V)
    (hPoisson : ∀ x, laplacian src dst length (G p) x =
      mu x - (if x = p then 1 else 0))
    (hMean : ∑ x : V, mu x * G p x = 0) :
    G p p ≤ 0 := by
  have hEnergy := graphGreen_diagonal_energy src dst length
    (fun e => ne_of_gt (hLength e)) mu G p hPoisson hMean
  have hNonneg : 0 ≤ potentialEnergy src dst length (G p) := by
    unfold potentialEnergy
    exact Finset.sum_nonneg (fun e _ =>
      div_nonneg (sq_nonneg _) (le_of_lt (hLength e)))
  linarith

/-- A normalized solution of the actual graph Poisson equation is
necessarily symmetric in its two vertex arguments. The proof combines
Green's identity with the zero-average normalization. -/
theorem graphGreen_symmetric (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, length e ≠ 0) (mu : V → ℝ)
    (G : V → V → ℝ)
    (hPoisson : ∀ p x, laplacian src dst length (G p) x =
      mu x - (if x = p then 1 else 0))
    (hMean : ∀ p, ∑ x : V, mu x * G p x = 0)
    (p q : V) :
    G p q = G q p := by
  have hEvaluate (a b : V) :
      (∑ x : V, G a x * laplacian src dst length (G b) x) =
        -(G a b) := by
    calc
      _ = ∑ x : V, G a x * (mu x - (if x = b then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hPoisson b x]
      _ = (∑ x : V, G a x * mu x) -
        (∑ x : V, G a x * (if x = b then 1 else 0)) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
      _ = _ := by
        have hs : (∑ x : V, G a x * mu x) =
            (∑ x : V, mu x * G a x) := by
          apply Finset.sum_congr rfl
          intro x _
          ring
        rw [hs, hMean a, pointCharge_pairing]
        ring
  have hSelf := graphLaplacian_selfAdjoint src dst length hLength
    (G p) (G q)
  rw [hEvaluate p q, hEvaluate q p] at hSelf
  linarith

end ArithCoh.Faltings.Degeneration
