import Iut.WallEquiv.NonDerivable

/-!
# A contract counterexample to the scalar variant comparison

Uncompiled draft. Verification and completion status are recorded in `RESULT.txt`.

This file targets upstream commit `0fdaadca72db4e95854ad3daa4fc9fb6a42d7726`.
It instantiates the upstream abstraction `Thm311Package`, including all of its
structural, multiradiality, transport and volume-calculus fields, while the scalar
comparison `-a ≤ R` fails. Thus those abstract contracts alone do not imply even
the scalar variant comparison, rather than merely failing to imply Step (xi).

The package deliberately decouples its arithmetic numbers from genuine initial
Θ-data. No realization by genuine Θ-data is asserted, and this is neither a
counterexample to IUT nor a refutation of ABC. The exact scope is the upstream
package abstraction; its faithfulness map from genuine data is one-way.
-/

namespace Iut.UpstreamAssumed

open Wall WallEquiv.NonDerivable

noncomputable section

/-- A complete instance of the upstream contract package with
`ℓ = 7`, `logQ = 14`, `a = 1`, `V = 0` and `R = -2`.
Its required coupling is `V - s*a ≤ R`, namely `-14/3 ≤ -2`. -/
def scalarCounterpackage : Thm311Package :=
  family 7 (by norm_num) (by norm_num) 14 (by norm_num) 0 (-2) (by
    rw [sFactor_eq (by norm_num)]
    norm_num)

/-- The desired scalar comparison fails: in this package it is `-1 ≤ -2`. -/
theorem scalarCounterpackage_not_comparison :
    ¬ (-scalarCounterpackage.a ≤ scalarCounterpackage.R) := by
  change ¬ (-(14 / (2 * (7 : ℝ))) ≤ (-2 : ℝ))
  norm_num

/-- All upstream package fields are witnessed by the actual package value;
the parameters and the failure of the scalar comparison are explicit. -/
theorem exists_package_not_scalarComparison :
    ∃ P : Thm311Package,
      P.ell = 7 ∧ P.logQ = 14 ∧ P.a = 1 ∧ P.V = 0 ∧ P.R = -2 ∧ ¬ (-P.a ≤ P.R) := by
  refine ⟨scalarCounterpackage, rfl, rfl, ?_, rfl, rfl,
    scalarCounterpackage_not_comparison⟩
  change 14 / (2 * (7 : ℝ)) = 1
  norm_num

/-- The abstract package contracts cannot force the scalar variant comparison. -/
theorem not_forall_package_scalarComparison :
    ¬ (∀ P : Thm311Package, -P.a ≤ P.R) := by
  intro h
  exact scalarCounterpackage_not_comparison (h scalarCounterpackage)

/-- Step (xi) also fails, since upstream proves that it implies the comparison. -/
theorem scalarCounterpackage_not_xi : ¬ scalarCounterpackage.Xi := by
  intro h
  exact scalarCounterpackage_not_comparison (scalarCounterpackage.variant_of_xi h)

end

end Iut.UpstreamAssumed
