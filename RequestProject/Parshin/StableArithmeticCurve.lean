module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Stable arithmetic curves from actual data (M1 object layer)

This module defines the object layer for the DRR–Parshin roadmap milestone M1:
a `StableArithmeticCurve` built from ACTUAL data (genus, nodes with local
equations `xy = π ^ n`, residue degrees, archimedean embedding counts).

This is DATA, not a conclusion: no field asserts Noether, normality, heights,
or a Hodge basis. The thickness-weighted discriminant `Dthick` and the
unweighted node count `Rcontracted` are derived from the node data and kept
SEPARATE (roadmap ground rule): Noether and the χ ledger use thickness;
Parshin's formula (10) uses the contracted count. The bridge `+3 * (D - R)`
is the elementary identity `dthick_sub_rcontracted` below.

Metric conventions (frozen here, roadmap decision A): `δF` is the archimedean
norm defect of the integral Mumford isomorphism, L² on `λ`, Arakelov on the
Deligne pairing. The sign and the `4 * g * log (2 * π)` normalization are fixed
in `ExternalInputs.lean` / `ParshinAdapter.lean`, not here.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArithCoh.Parshin

/-- A node of a special fibre, recorded via its local equation `xy = π ^ n`.
`thickness` is the exponent `n ≥ 1`; `residueDeg` is the residue degree of the
node over its prime. -/
structure CurveNode where
  thickness : ℕ
  residueDeg : ℕ
  thickness_pos : 0 < thickness
  residueDeg_pos : 0 < residueDeg

/-- A stable arithmetic curve from actual data.

* `genus`: the genus `g` of the generic fibre.
* `nodes`: the finite set of nodes of the special fibres, each with its local
  equation `xy = π ^ n` (recorded as `thickness = n`) and residue degree.
* `numRealEmbed`, `numComplexEmbed`: archimedean embedding counts.
* `nonhyperelliptic`: property of the generic fibre (used for (M) at `g = 3`).

The scheme model itself is future work (M2); the node equations are its
numerical content for the discriminant. -/
structure StableArithmeticCurve where
  genus : ℕ
  genus_pos : 0 < genus
  numNodes : ℕ
  nodes : Fin numNodes → CurveNode
  numRealEmbed : ℕ
  numComplexEmbed : ℕ
  nonhyperelliptic : Prop

/-- `D_thick`: total node thickness, weighted by residue degree.
Used by Noether and the χ ledger. Kept SEPARATE from `Rcontracted`. -/
def Dthick (X : StableArithmeticCurve) : ℝ :=
  ∑ i : Fin X.numNodes, ((X.nodes i).thickness : ℝ) * ((X.nodes i).residueDeg : ℝ)

/-- `R_contracted`: each node counted once, weighted by residue degree.
Used by Parshin's formula (10). Kept SEPARATE from `Dthick`. -/
def Rcontracted (X : StableArithmeticCurve) : ℝ :=
  ∑ i : Fin X.numNodes, ((X.nodes i).residueDeg : ℝ)

/-- Bridge: `D_thick - R_contracted = Σ (thickness - 1) * residueDeg`.
The `+3 * (D - R)` term of the thickness erratum ledger is `3` times this. -/
theorem dthick_sub_rcontracted (X : StableArithmeticCurve) :
    Dthick X - Rcontracted X
      = ∑ i : Fin X.numNodes,
          (((X.nodes i).thickness : ℝ) - 1) * ((X.nodes i).residueDeg : ℝ) := by
  unfold Dthick Rcontracted
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Node thicknesses are nonnegative. -/
theorem dthick_nonneg (X : StableArithmeticCurve) : 0 ≤ Dthick X := by
  unfold Dthick
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- The contracted count is nonnegative. -/
theorem rcontracted_nonneg (X : StableArithmeticCurve) : 0 ≤ Rcontracted X := by
  unfold Rcontracted
  apply Finset.sum_nonneg
  intro i _
  positivity

end ArithCoh.Parshin
