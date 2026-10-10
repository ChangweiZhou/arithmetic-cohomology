import RequestProject.Faltings.GraphPoisson
import RequestProject.Parshin.PrymCommonCover.GraphEnergy
import Mathlib.Tactic

/-!
# Faltings (2021), Lemma 2: uniform graph projection bounds beyond rank one

For an arbitrary finite oriented graph, positive edge lengths, and an
actual solution of the unit-charge graph Poisson equation, prove each
edge's electrical current has magnitude at most one. The proof uses
potential superlevel sets and the existing *actual divergence/cut*
identity; it is independent of all ratios of edge lengths.

Apply this to the existing UnitPoissonSystem interface to produce
the s-orthogonal projection of each coordinate flow onto divergence-zero
cycle flows. Its basis coefficients have a uniform bound of 2, regardless
of the lengths and the graph's cycle rank.

The graph Poisson system is used as an explicit existing producer input.
This file DOES NOT construct it from graph connectedness and DOES NOT
identify the graph flow with the analytic Jacobian of a degeneration.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Degeneration

open ArithCoh.Parshin
open ArithCoh.Parshin.Envelope
open ArithCoh.Parshin.PrymCommonCover

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- A potential superlevel vertex cut, with equality assigned to the
low-potential side. -/
noncomputable def upperVertices (u : V → ℝ) (t : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => t < u v)

theorem mem_upperVertices (u : V → ℝ) (t : ℝ) (v : V) :
    v ∈ upperVertices u t ↔ t < u v := by
  classical
  simp [upperVertices]

/-- One summand in the actual oriented cut flux. -/
def cutTerm (src dst : E → V) (f : E → ℝ)
    (S : Finset V) (e : E) : ℝ :=
  (if src e ∈ S then f e else 0) -
    (if dst e ∈ S then f e else 0)

/-- Each current crossing a superlevel cut points outward. -/
theorem current_upper_cut_term_nonneg
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (u : V → ℝ) (t : ℝ) (e : E) :
    0 ≤ cutTerm src dst (current src dst length u)
      (upperVertices u t) e := by
  by_cases hs : t < u (src e)
  · by_cases hd : t < u (dst e)
    · simp [cutTerm, mem_upperVertices, hs, hd]
    · have hdiff : 0 ≤ u (src e) - u (dst e) := by
        have hlow : u (dst e) ≤ t := le_of_not_gt hd
        linarith
      have hcur : 0 ≤ current src dst length u e := by
        unfold current gradient
        exact div_nonneg hdiff (le_of_lt (hLength e))
      simpa [cutTerm, mem_upperVertices, hs, hd] using hcur
  · by_cases hd : t < u (dst e)
    · have hdiff : 0 ≤ u (dst e) - u (src e) := by
        have hlow : u (src e) ≤ t := le_of_not_gt hs
        linarith
      have hcur : 0 ≤ -(current src dst length u e) := by
        have heq : -(current src dst length u e) =
            (u (dst e) - u (src e)) / length e := by
          unfold current gradient
          ring
        rw [heq]
        exact div_nonneg hdiff (le_of_lt (hLength e))
      simpa [cutTerm, mem_upperVertices, hs, hd] using hcur
    · simp [cutTerm, mem_upperVertices, hs, hd]

/-- The flux of a unit-charge potential through ANY vertex cut is at most
one. This is an explicit consequence of the source/sink Poisson equation,
not a positivity or projection assumption. -/
theorem unit_poisson_cutFlux_le_one
    (src dst : E → V) (length : E → ℝ) (u : V → ℝ)
    (p q : V)
    (hPoisson : ∀ v, laplacian src dst length u v =
      vertexCharge p v - vertexCharge q v)
    (S : Finset V) :
    cutFlux src dst (current src dst length u) S ≤ 1 := by
  classical
  have hSum :
      (∑ v ∈ S, (vertexCharge p v - vertexCharge q v)) =
        (if p ∈ S then (1 : ℝ) else 0) -
          (if q ∈ S then (1 : ℝ) else 0) := by
    simp [vertexCharge, Finset.sum_sub_distrib]
  calc
    cutFlux src dst (current src dst length u) S =
        ∑ v ∈ S, divergence src dst (current src dst length u) v :=
        (sum_divergence_eq_cut src dst _ S).symm
    _ = ∑ v ∈ S, (vertexCharge p v - vertexCharge q v) := by
      apply Finset.sum_congr rfl
      intro v _
      exact hPoisson v
    _ = (if p ∈ S then (1 : ℝ) else 0) -
        (if q ∈ S then (1 : ℝ) else 0) := hSum
    _ ≤ 1 := by split_ifs <;> norm_num

/-- A designated cut summand cannot exceed the total cut flux when
all other summands are nonnegative. -/
theorem upper_cutTerm_le_flux
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (u : V → ℝ) (t : ℝ) (e : E) :
    cutTerm src dst (current src dst length u)
        (upperVertices u t) e ≤
      cutFlux src dst (current src dst length u) (upperVertices u t) := by
  let S := upperVertices u t
  let f := current src dst length u
  have hnonneg : ∀ a : E, 0 ≤ cutTerm src dst f S a :=
    fun a => current_upper_cut_term_nonneg src dst length hLength u t a
  have hbound :
      cutTerm src dst f S e ≤
        ∑ a : E, cutTerm src dst f S a := by
    calc
      _ = ∑ a : E,
          if a = e then cutTerm src dst f S a else 0 := by
            classical
            simp
      _ ≤ ∑ a : E, cutTerm src dst f S a := by
        apply Finset.sum_le_sum
        intro a _
        by_cases h : a = e
        · simp [h]
        · simpa [h] using hnonneg a
  simpa only [cutFlux, cutTerm, S, f] using hbound

/-- The absolute current on any individual edge is at most the injected
unit charge, independently of all positive edge-length ratios. -/
theorem unit_poisson_current_abs_le_one
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (u : V → ℝ) (p q : V)
    (hPoisson : ∀ v, laplacian src dst length u v =
      vertexCharge p v - vertexCharge q v)
    (e : E) :
    |current src dst length u e| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · by_cases h : u (src e) < u (dst e)
    · let S := upperVertices u (u (src e))
      have hsrc : src e ∉ S := by
        intro hs
        exact (lt_irrefl _)
          ((mem_upperVertices u (u (src e)) (src e)).mp hs)
      have hdst : dst e ∈ S :=
        (mem_upperVertices u (u (src e)) (dst e)).mpr h
      have hterm : cutTerm src dst (current src dst length u) S e =
          -(current src dst length u e) := by
        simp [cutTerm, hsrc, hdst]
      have hb := upper_cutTerm_le_flux src dst length hLength u (u (src e)) e
      change cutTerm src dst (current src dst length u) S e ≤
        cutFlux src dst (current src dst length u) S at hb
      rw [hterm] at hb
      have hbound := hb.trans (unit_poisson_cutFlux_le_one src dst length u p q hPoisson S)
      linarith
    · have hdiff : 0 ≤ u (src e) - u (dst e) := by
        have hn := le_of_not_gt h
        linarith
      have hcur : 0 ≤ current src dst length u e := by
        unfold current gradient
        exact div_nonneg hdiff (le_of_lt (hLength e))
      linarith
  · by_cases h : u (dst e) < u (src e)
    · let S := upperVertices u (u (dst e))
      have hsrc : src e ∈ S :=
        (mem_upperVertices u (u (dst e)) (src e)).mpr h
      have hdst : dst e ∉ S := by
        intro hs
        exact (lt_irrefl _)
          ((mem_upperVertices u (u (dst e)) (dst e)).mp hs)
      have hterm : cutTerm src dst (current src dst length u) S e =
          current src dst length u e := by
        simp [cutTerm, hsrc, hdst]
      have hb := upper_cutTerm_le_flux src dst length hLength u (u (dst e)) e
      change cutTerm src dst (current src dst length u) S e ≤
        cutFlux src dst (current src dst length u) S at hb
      rw [hterm] at hb
      exact hb.trans (unit_poisson_cutFlux_le_one src dst length u p q hPoisson S)
    · have hdiff : 0 ≤ u (dst e) - u (src e) := by
        have hn := le_of_not_gt h
        linarith
      have hcur : 0 ≤ -(current src dst length u e) := by
        have heq : -(current src dst length u e) =
            (u (dst e) - u (src e)) / length e := by
          unfold current gradient
          ring
        rw [heq]
        exact div_nonneg hdiff (le_of_lt (hLength e))
      linarith

/-- The orthogonal circulation remaining after subtracting the
electrical unit flow induced by one ambient coordinate edge. -/
def projectionBasisFlow (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (e : E) : E → ℝ :=
  fun a => edgeUnitFlow e a -
    current src dst length (U.potential (src e) (dst e)) a

/-- A projection basis flow is an ACTUAL graph cycle: its divergence
vanishes at every vertex, including in the presence of loop edges. -/
theorem projectionBasisFlow_divergence_zero
    (src dst : E → V) (length : E → ℝ)
    (U : UnitPoissonSystem src dst length) (e : E) (v : V) :
    divergence src dst (projectionBasisFlow src dst length U e) v = 0 := by
  change divergence src dst
      (fun a => edgeUnitFlow e a -
        current src dst length (U.potential (src e) (dst e)) a) v = 0
  rw [divergence_sub, edgeUnitFlow_divergence]
  change vertexCharge (src e) v - vertexCharge (dst e) v -
    laplacian src dst length (U.potential (src e) (dst e)) v = 0
  rw [U.poisson]
  ring

/-- Weighted orthogonality of the residual electrical flow against
every divergence-zero cycle; the projection was not assumed. -/
theorem projectionBasisFlow_orthogonal
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, length e ≠ 0)
    (U : UnitPoissonSystem src dst length)
    (e : E) (cycle : E → ℝ)
    (hCycle : ∀ v, divergence src dst cycle v = 0) :
    (∑ a : E, length a *
      (edgeUnitFlow e a - projectionBasisFlow src dst length U e a) *
        cycle a) = 0 := by
  have hResidual (a : E) :
      edgeUnitFlow e a - projectionBasisFlow src dst length U e a =
        current src dst length (U.potential (src e) (dst e)) a := by
    unfold projectionBasisFlow
    ring
  simp_rw [hResidual]
  rw [weighted_pairing src dst length hLength]
  simp [hCycle]

/-- Each coordinate of the genuine graph-cycle projection of a basis
edge has absolute value at most 2, UNIFORMLY in the edge lengths,
for arbitrary graph cycle rank. -/
theorem projectionBasisFlow_abs_le_two
    (src dst : E → V) (length : E → ℝ)
    (hLength : ∀ e, 0 < length e)
    (U : UnitPoissonSystem src dst length)
    (e a : E) :
    |projectionBasisFlow src dst length U e a| ≤ 2 := by
  have hCurrent := unit_poisson_current_abs_le_one src dst length hLength
    (U.potential (src e) (dst e)) (src e) (dst e)
    (U.poisson (src e) (dst e)) a
  have hBasis : |edgeUnitFlow e a| ≤ (1 : ℝ) := by
    by_cases h : a = e
    · simp [edgeUnitFlow, h]
    · simp [edgeUnitFlow, h]
  unfold projectionBasisFlow
  calc
    _ ≤ |edgeUnitFlow e a| +
        |current src dst length (U.potential (src e) (dst e)) a| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hBasis hCurrent
    _ = 2 := by norm_num

end ArithCoh.Faltings.Degeneration
