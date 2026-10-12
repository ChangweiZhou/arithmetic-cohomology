import RequestProject.Faltings.Calculus.ForwardLocalCartierProducer
import RequestProject.Faltings.Calculus.FiniteCartierIntersectionArtinian

/-!
# Faltings 1984 §2: zero-dimensional proper intersections -> actual finite kernel

This is the original-scheme consumer of the independently proved
Noetherian/Artinian local theorem. It removes the raw
"finite Cartier length" hypothesis from ForwardLocalCartierProducer,
substituting only the geometric isolated-intersection condition that
the quotient stalk of (f_p,f_q) has Krull dimension at most zero.

The signed Green contribution, geometric diagonal self-intersection
and finite prime support are unchanged; unlike earlier conditional
numeric kernels, multiplicities here are the natural-number lengths
of the original arithmetic surface's actual stalk quotients.

The remaining independent geometric obligations are:
(1) the original finite-type surface's stalks are Noetherian;
(2) the two DISTINCT Cartier divisors meet properly (isolated
    zero-dimensional local quotient), checked at original stalks;
(3) diagonal adjunction / analytic Green regular-part normalization;
(4) finite support and residual prime/base-place identification.

No diagonal finiteness, Riemann-Roch, Hodge sign or global
intersection symmetry is assumed. The local symmetry is derived
from existing Cartier quotient exchange and Green reciprocity.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The proper-local intersection certificate required by the
forward construction is DERIVED from zero-dimensionality rather
than separately supplied as finite module length. -/
theorem schemeCartierMultiplicity_length_of_zeroDim
    (X : Scheme) (point : Z → X)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hNoetherian :
      ∀ z : Z, IsNoetherianRing (X.presheaf.stalk (point z)))
    (hProper : ∀ p q : Prime, p ≠ q → ∀ z : Z,
      Ring.KrullDimLE 0
        ((X.presheaf.stalk (point z)) ⧸
          intersectionIdeal (X.presheaf.stalk (point z))
            (equation p z) (equation q z)))
    (p q : Prime) (hpq : p ≠ q) (z : Z) :
    finiteCartierIntersectionLength
      (X.presheaf.stalk (point z)) (equation p z) (equation q z) =
      (schemeCartierMultiplicity X point equation p q z : ℕ∞) := by
  apply schemeCartierMultiplicity_length X point equation ?_ p q hpq z
  intro p' q' hpq' z'
  letI : IsNoetherianRing (X.presheaf.stalk (point z')) :=
    hNoetherian z'
  exact finiteCartierIntersectionAt_ne_top_of_zeroDim
    X (point z') (equation p' z') (equation q' z')
    (hProper p' q' hpq' z')

/-- The source's actual finite/stalk intersection and Green
reciprocity prove symmetry of the complete formal arithmetic
divisor pairing from Noetherian isolated intersections. The
previous `hFinite` assumption has been discharged. -/
theorem projectiveCurveArakelovPairing_symm_of_zeroDim
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hNoetherian :
      ∀ z : Z, IsNoetherianRing (C.X.presheaf.stalk (point z)))
    (hProper : ∀ p q : Prime, p ≠ q → ∀ z : Z,
      Ring.KrullDimLE 0
        ((C.X.presheaf.stalk (point z)) ⧸
          intersectionIdeal (C.X.presheaf.stalk (point z))
            (equation p z) (equation q z)))
    (P : Z → Ideal (𝓞 K))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
      (totalArithmeticKernel P
        (schemeCartierMultiplicity C.X point equation)
        selfFinite green) degree D E =
      arakelovPairingReverse
        (totalArithmeticKernel P
          (schemeCartierMultiplicity C.X point equation)
          selfFinite green) degree E D := by
  apply projectiveCurveArakelovPairing_symm_of_localCartier
    C point equation ?_ P selfFinite green hGreen degree D E
  intro p q hpq z
  letI : IsNoetherianRing (C.X.presheaf.stalk (point z)) :=
    hNoetherian z
  exact finiteCartierIntersectionAt_ne_top_of_zeroDim
    C.X (point z) (equation p z) (equation q z)
    (hProper p q hpq z)

end ArithCoh.Faltings.Calculus
