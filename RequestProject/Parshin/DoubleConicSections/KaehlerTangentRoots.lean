import RequestProject.Parshin.DoubleConicSections.JacobianFiveAdic
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Tactic

/-!
# First-order deformation in the ACTUAL double-conic chart

The three coordinate functions are lifted to the genuine trivial square-zero
extension A ⊕ Aε, with ε²=0. We verify BOTH defining equations directly
in that ring. This constructs no formal curve, sheaf, or global tangent
vector by assumption; an algebra homomorphism from the AdjoinRoot tower
must subsequently be built from this root data.

The tangent vector is
  δz=4yu, δu=8yz³, δy=2u-4az³
and works integrally over *any* commutative base ring.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]
abbrev ChartDual (a : R) := TrivSqZeroExt (Chart R a) (Chart R a)

def dualZ (a : R) : ChartDual a :=
  (chartZ a, 4 * chartY a * chartU a)

def dualU (a : R) : ChartDual a :=
  (chartU a, 8 * chartY a * chartZ a ^ 3)

def dualY (a : R) : ChartDual a :=
  (chartY a,
    2 * chartU a -
      4 * algebraMap R (Chart R a) a * chartZ a ^ 3)

/-- The lifted U root satisfies its actual monic quadratic equation.
Both constant and infinitesimal coefficients are checked, for all R,a. -/
theorem dual_u_relation (a : R) :
    dualU a ^ 2 = 1 + dualZ a ^ 4 := by
  apply TrivSqZeroExt.ext
  · change chartU a ^ 2 = 1 + chartZ a ^ 4
    exact chart_u_relation a
  · change 2 * chartU a * (8 * chartY a * chartZ a ^ 3) =
      4 * chartZ a ^ 3 * (4 * chartY a * chartU a)
    ring

/-- The lifted Y root satisfies its actual monic quadratic equation. -/
theorem dual_y_relation (a : R) :
    dualY a ^ 2 =
      dualZ a -
        TrivSqZeroExt.inl (algebraMap R (Chart R a) a) * dualU a := by
  apply TrivSqZeroExt.ext
  · change chartY a ^ 2 =
      chartZ a - algebraMap R (Chart R a) a * chartU a
    exact chart_y_relation a
  · change
      2 * chartY a *
        (2 * chartU a -
          4 * algebraMap R (Chart R a) a * chartZ a ^ 3) =
      4 * chartY a * chartU a -
        algebraMap R (Chart R a) a *
          (8 * chartY a * chartZ a ^ 3)
    ring

/-- Forgetting the tangent component recovers all three actual generators. -/
theorem dual_generators_reduce (a : R) :
    (dualZ a).fst = chartZ a ∧
      (dualU a).fst = chartU a ∧
      (dualY a).fst = chartY a := by
  exact ⟨rfl,rfl,rfl⟩

end ArithCoh.Parshin.DoubleConicSections
