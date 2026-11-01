module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jorgenson §7: Faltings and Quillen metrics

All metrics are in logarithmic form (h = log H); `c` is the Arakelov
structure constant c_{Δ,Ar}(X) and `a` is Deligne's constant a(g).

* Theorem 7.2 (`theorem_7_2`): the quotient (7.7)
  log det Δ_{S⊗L} - log‖θ‖²([L], Ω) is independent of L (its dd^c vanishes on the
  compact Jacobian — cited [ABMNV], [Sm]), so it is fixed by the case L = O,
  which is Theorem 1.2.
* Theorem 7.3 from the paper's own route (`theorem_7_3`): (7.12) at coalesced
  points, i.e. (7.14), together with [J1]'s (7.13) whose right-hand side is the
  same, give δ(X) + 8 log 2π = -6 c + a(g).
* Theorem 7.4 (`theorem_7_4`): h_F = C + h_Q for a constant C (equal Chern
  forms on O(-Θ)); the normalization (7.6) versus (0.7), with one factor 2π
  from a residue and one from Serre duality, gives C = -c - 2 log 2π.
* The summary relations (`summary_theorem_7_3`): from
  h_Q = (a - 2c)/4 + h_Θ, h_F = δ/4 + h_Θ (7.8) and Theorem 7.4, the relation of
  Theorem 7.3 follows again.
-/

@[expose] public noncomputable section

open Real

namespace ArithCoh.Jorgenson.Section7

/-- **Theorem 7.2**: if the quotient (7.7) is independent of the degree-zero
sheaf L and Theorem 1.2 holds for L = O, then the bosonization formula holds
for every L. -/
theorem theorem_7_2 {Jac : Type*} (O : Jac) (a c : ℝ) (logDetSL logThetaL : Jac → ℝ)
    (hconst : ∀ L, logDetSL L - logThetaL L = logDetSL O - logThetaL O)
    (thm12 : a / 4 = logDetSL O + c / 2 - logThetaL O) (L : Jac) :
    a / 4 = logDetSL L + c / 2 - logThetaL L := by
  have := hconst L
  linarith

/-- **Theorem 7.3** from (7.13) and (7.14): both equal the same
log((det Δ_{L,Ar}/det⟨η_i,η_j⟩)‖W(η_i(P))‖²) =: R. -/
theorem theorem_7_3 (a c δ logThetaSP R : ℝ)
    (eq_7_14 : a / 4 - c / 2 + logThetaSP = R)
    (eq_7_13 : 2 * Real.log (2 * π) + c + δ / 4 + logThetaSP = R) :
    δ + 8 * Real.log (2 * π) = -6 * c + a := by
  linarith

/-- **Theorem 7.4**: if h_F - h_Q is a constant C on all L and the normalizing
sheaf L₀ = K ⊗ O(Q) has h_F(L₀) = -c - 2 log 2π + h_Q(L₀), then the relation
holds for every L. -/
theorem theorem_7_4 {Line : Type*} (c C : ℝ) (hF hQ : Line → ℝ) (L₀ : Line)
    (hchern : ∀ L, hF L = C + hQ L)
    (hnorm : hF L₀ = -c - 2 * Real.log (2 * π) + hQ L₀) (L : Line) :
    hF L = -c - 2 * Real.log (2 * π) + hQ L := by
  have h0 := hchern L₀
  have h1 := hchern L
  have hC : C = -c - 2 * Real.log (2 * π) := by linarith
  rw [h1, hC]

/-- The summary of §7: the three relations between the Quillen, Faltings and
theta metrics imply Theorem 7.3. -/
theorem summary_theorem_7_3 (a c δ hQ hF hΘ : ℝ)
    (quillen : hQ = (a - 2 * c) / 4 + hΘ)
    (faltings : hF = δ / 4 + hΘ)
    (thm74 : hF = -c - 2 * Real.log (2 * π) + hQ) :
    δ + 8 * Real.log (2 * π) = -6 * c + a := by
  linarith

end ArithCoh.Jorgenson.Section7
