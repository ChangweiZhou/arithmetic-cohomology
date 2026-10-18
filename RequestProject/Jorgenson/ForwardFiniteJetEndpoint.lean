module

public import RequestProject.Jorgenson.ForwardCollarRegular
public import Mathlib.Tactic.Ring

/-!
# Finite regular jets: exact local no-log normalization

This assembles the genuine monomial collar primitives already present in
ForwardCollarRegular, without claiming global normalized-differential
gluing or Fay's period asymptotic.
Uncompiled draft: Lean kernel verification is still required.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardPlumbing

/-- A finite Taylor jet of a regular one-form coefficient. -/
def regularJet (S : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ S, a k * z ^ k

/-- Primitive with zero constant term, hence no logarithmic singularity. -/
def regularJetPrimitive (S : Finset ℕ) (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ S, a k * z ^ (k + 1) / ((k + 1 : ℕ) : ℂ)

/-- Its primitive vanishes exactly at the nodal coordinate z = 0. -/
theorem regularJetPrimitive_zero (S : Finset ℕ) (a : ℕ → ℂ) :
    regularJetPrimitive S a 0 = 0 := by
  simp [regularJetPrimitive]

/-- The nodal endpoint correction is exactly a sum of positive powers
of the smoothing parameter, never a logarithmic term. -/
theorem regularJetPrimitive_crossing (S : Finset ℕ) (a : ℕ → ℂ)
    (tau : ℂ) (eps : ℝ) :
    regularJetPrimitive S a (tau / (eps : ℂ)) =
      ∑ k ∈ S, a k * (tau / (eps : ℂ)) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) := rfl

/-- Algebraic separation of the constant endpoint from the
τ-dependent terms on a fixed collar chart. -/
theorem regularJet_crossing_endpoint (S : Finset ℕ) (a : ℕ → ℂ)
    (tau : ℂ) (eps : ℝ) :
    regularJetPrimitive S a (tau / (eps : ℂ)) -
      regularJetPrimitive S a (eps : ℂ) =
      ∑ k ∈ S, (a k * (tau / (eps : ℂ)) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ) -
        a k * (eps : ℂ) ^ (k + 1) /
        ((k + 1 : ℕ) : ℂ)) := by
  simp only [regularJetPrimitive, ← Finset.sum_sub_distrib]

end ArithCoh.Jorgenson.ForwardPlumbing
