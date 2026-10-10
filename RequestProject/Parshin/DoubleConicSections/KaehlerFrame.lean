import RequestProject.Parshin.DoubleConicSections.JacobianPresentation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-!
# Link the exact Jacobian presentation to the ACTUAL Kähler differential

All use the actual KahlerDifferential R (Chart R a), not a record standing
in for it. The map constructed here is a well-defined A-linear map from the
Jacobain relation quotient to this actual module. Its isomorphism property is
not asserted until the conormal/universal derivation comparison is proved.

The explicit omega-generator below is an ACTUAL differential, constructed
as an A-linear combination of universal differentials.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]

/-- Construct the differential generator candidate from the universal
derivation of the actual chart ring. No generator property is assumed. -/
def chartKaehlerFrame (a : R) (P Q : Chart R a) :
    KaehlerDifferential R (Chart R a) :=
  P • KaehlerDifferential.D R (Chart R a) (chartY a) +
  Q • KaehlerDifferential.D R (Chart R a) (chartU a)

/-- Derived universal differential formulas from the REAL quotient relations,
and from the named Bezout coefficients. The last line is dz = 4 y u * theta. -/
theorem chartKaehlerFrame_coordinates
    (a : R) (P Q : Chart R a)
    (hPQ : P*(2*chartU a -
        4*algebraMap R (Chart R a) a*chartZ a^3) +
        Q*(8*chartY a*chartZ a^3) = 1) :
    KaehlerDifferential.D R (Chart R a) (chartY a) =
      (2*chartU a -
        4*algebraMap R (Chart R a) a*chartZ a^3) •
          chartKaehlerFrame a P Q ∧
    KaehlerDifferential.D R (Chart R a) (chartU a) =
      (8*chartY a*chartZ a^3) • chartKaehlerFrame a P Q ∧
    KaehlerDifferential.D R (Chart R a) (chartZ a) =
      (4*chartY a*chartU a) • chartKaehlerFrame a P Q := by
  let D := KaehlerDifferential.D R (Chart R a)
  obtain ⟨eta, ⟨hy, hu, hz⟩, _⟩ :=
    chart_derivation_one_coefficient a D P Q hPQ
  have hframe : chartKaehlerFrame a P Q = eta := by
    change P • D (chartY a) + Q • D (chartU a) = eta
    rw [hy, hu]
    calc
      P • ((2*chartU a -
          4*algebraMap R (Chart R a) a*chartZ a^3) • eta) +
        Q • ((8*chartY a*chartZ a^3) • eta) =
        (P*(2*chartU a -
          4*algebraMap R (Chart R a) a*chartZ a^3) +
          Q*(8*chartY a*chartZ a^3)) • eta := by module
      _ = eta := by rw [hPQ]; simp
  rw [hframe]
  exact ⟨hy, hu, hz⟩

/-- Multiplication by an actual differential is an A-linear map. -/
def frameScalarLinear (a : R) (theta : KaehlerDifferential R (Chart R a)) :
    Chart R a →ₗ[Chart R a] KaehlerDifferential R (Chart R a) where
  toFun c := c • theta
  map_add' x y := by exact add_smul x y theta
  map_smul' r x := by exact (smul_smul r x theta).symm

/-- A map from the genuine, explicitly verified Jacobian quotient to the
genuine Kahler module. It requires NO assumed sheaf comparison.

This map is not yet called an equivalence, and no surjectivity or
injectivity result is hidden in its type. -/
def presentedToChartKaehler
    (a : R) (P Q : Chart R a)
    (hPQ : P*(2*chartU a -
        4*algebraMap R (Chart R a) a*chartZ a^3) +
        Q*(8*chartY a*chartZ a^3) = 1) :
    jacobianPresentedModule
      (2*chartU a -
        4*algebraMap R (Chart R a) a*chartZ a^3)
      (8*chartY a*chartZ a^3) →ₗ[Chart R a]
        KaehlerDifferential R (Chart R a) :=
  (frameScalarLinear a (chartKaehlerFrame a P Q)).comp
    (jacobianPresentedEquiv _ _ P Q hPQ).toLinearMap

end ArithCoh.Parshin.DoubleConicSections
