module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Cycles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Homology and cycles — residues and the period matrix (§4, part 3)

Residues `ρ_{k,e}` of the differentials `α_k` (the dual basis of `X^∨`),
node parameters `s_e > 0`, and the imaginary part `Y` of the period
matrix with the paper's asymptotic
`Y_{kl} = Σ_e s_e ρ_{k,e} ρ_{l,e} / (2π)` up to a uniformly bounded term,
plus the lower bound by a positive multiple of the unit matrix for
large `s_e`. The asymptotic and the bound are NAMED analytic inputs.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- Residue and period-matrix data. -/
public structure DiffData extends CycleData where
  /-- Residues `ρ_{k,e}` (real, via the `X_ℝ` identification). -/
  rho : Fin toCycleShape.r → Fin toCycleShape.nE → ℝ
  /-- `ρ_1, …, ρ_r` is the dual basis: `ρ_k(e_j) = δ_{kj}`. -/
  dualBasis : ∀ k j : Fin toCycleShape.r,
    rho k (chosenEdges j) = if k = j then 1 else 0
  /-- Node parameters `s_e > 0`. -/
  se : Fin toCycleShape.nE → ℝ
  /-- Positivity of the node parameters. -/
  se_pos : ∀ e, 0 < se e
  /-- Imaginary part `Y` of the period matrix (symmetric). -/
  Y : Fin toCycleShape.r → Fin toCycleShape.r → ℝ
  /-- Symmetry of `Y`. -/
  Y_symm : ∀ k l, Y k l = Y l k
  /-- Uniformly bounded correction in the `Y` asymptotic. -/
  corr : Fin toCycleShape.r → Fin toCycleShape.r → ℝ
  /-- The correction is uniformly (in `s`) bounded. NAMED. -/
  corr_bounded : ∃ Cb, ∀ k l, |corr k l| ≤ Cb
  /-- §4: `Y` asymptotic. NAMED analytic input. -/
  Y_asymptotic : ∀ k l : Fin toCycleShape.r,
    Y k l = (∑ e : Fin toCycleShape.nE, se e * rho k e * rho l e) /
      (2 * Real.pi) + corr k l
  /-- §4: `Y` bounded below by a positive multiple of the unit matrix
  for large `s_e`. NAMED analytic input. -/
  Y_lower : ∃ c : ℝ, 0 < c ∧ ∃ S₀ : ℝ, 0 < S₀ ∧
    ∀ (hse : ∀ e : Fin toCycleShape.nE, S₀ ≤ se e) (x : Fin toCycleShape.r → ℝ),
      c * ∑ k, (x k) ^ 2 ≤ ∑ k, ∑ l, x k * Y k l * x l

end ArithCoh.Faltings.Degenerating.HomologyCycles
