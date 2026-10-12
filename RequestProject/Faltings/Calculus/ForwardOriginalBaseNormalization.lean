import RequestProject.Faltings.Calculus.ForwardLocalCartierAdditivity

/-!
# Faltings 1984 forward §1 -> §2: use the ACTUAL arithmetic base prime

The earlier local-stalk producer accepted a list P(z) of ideals of O_K.
This module constructs P(z) from the actual image of z in Spec(O_K).
IMPORTANT: it computes a BASE-PRIME-WEIGHTED auxiliary kernel only.
For a general closed point with residue degree f_z>1, the genuine
intersection weight is f_z*log #k(P_z), not just log #k(P_z).
The source-correct general producer is ForwardResidueCorrectedCartier;
ForwardResidueBaseComparison proves that the present kernel matches
it on residue-degree-ONE charts.

For the finite terms to be genuine log #k(v), the chosen intersection
points must lie over CLOSED finite primes: this is a separately
specified geometric hypothesis, hClosed, on that image. The input
cannot be inferred from relative projectivity alone, since points
may lie over the generic point.

We derive weighted local additivity and unit-frame invariance, now on
the actual original arithmetic base without a freely selected place.
The open predecessors remain regularity/semistability of C, existence
of the correct proper Cartier local equations, global gluing,
self-adjunction and Green metric.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField ArithCoh.Curves
open ArithCoh.Mumford.SurfaceCartierIntersection
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]

/-- The prime ideal in the ACTUAL number-field base lying below a
geometric point of the original arithmetic surface. There is NO
independent `P : Z → Ideal (O_K)` input. -/
noncomputable def originalSurfaceBaseIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X) (z : Z) : Ideal (𝓞 K) :=
  (C.f (point z)).asIdeal

/-- Arithmetic finite intersection from the ORIGINAL base morphism.
The log residue-cardinality coefficient comes from the actual
underlying prime ideal of f(z), not an abstract weight assignment. -/
noncomputable def originalSurfaceFiniteIntersection
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (f d : (z : Z) → C.X.presheaf.stalk (point z)) : ℝ :=
  schemeFiniteArithmeticIntersection C.X point
    (originalSurfaceBaseIdeal C point) f d

/-- The original-surface finite arithmetic pairing is additive for
proper Cartier equations. The source regularity and finite-length
assumptions are local predecessor facts, NOT the desired equality. -/
theorem originalSurfaceFiniteIntersection_mul_left
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (f g d : (z : Z) → C.X.presheaf.stalk (point z))
    (hClosed : ∀ z, (originalSurfaceBaseIdeal C point z).IsMaximal)
    (hRegular : ∀ z,
      IsRegular
        (Ideal.Quotient.mk
          (firstIdeal (C.X.presheaf.stalk (point z)) (d z))
          (g z)))
    (hFiniteF : ∀ z,
      finiteCartierIntersectionAt C.X (point z) (f z) (d z) ≠ ⊤)
    (hFiniteG : ∀ z,
      finiteCartierIntersectionAt C.X (point z) (g z) (d z) ≠ ⊤) :
    originalSurfaceFiniteIntersection C point
        (schemeCartierEquationProduct C.X point f g) d =
      originalSurfaceFiniteIntersection C point f d +
        originalSurfaceFiniteIntersection C point g d := by
  exact schemeFiniteArithmeticIntersection_mul_left
    C.X point (originalSurfaceBaseIdeal C point)
    f g d hRegular hFiniteF hFiniteG

/-- Genuine original arithmetic-surface prime-pair Green/Cartier
kernel using ACTUAL closed finite-base points rather than supplied
norm weights. The diagonal remains independently self-regularized. -/
noncomputable def originalSurfacePrimePairKernel
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) : ℝ :=
  totalArithmeticKernel (originalSurfaceBaseIdeal C point)
    (schemeCartierMultiplicity C.X point equation)
    selfFinite green p q

/-- Source-shaped symmetry of the original-geometry arithmetic kernel.
Only source-local properness/finite-length and Green reciprocity are
premises; no arbitrary multiplicity or intersection-symmetry input. -/
theorem originalSurfacePrimePairKernel_symm
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (hClosed : ∀ z, (originalSurfaceBaseIdeal C point z).IsMaximal)
    (hFinite : ∀ p q, p ≠ q → ∀ z,
      finiteCartierIntersectionAt C.X (point z)
        (equation p z) (equation q z) ≠ ⊤)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (hGreen : ∀ p q w, green p q w = green q p w)
    (p q : Prime) :
    originalSurfacePrimePairKernel C point equation selfFinite green p q =
      originalSurfacePrimePairKernel C point equation selfFinite green q p := by
  exact totalArithmeticKernel_symm_of_Cartier_Green
    (fun z => C.X.presheaf.stalk (point z))
    equation (schemeCartierMultiplicity C.X point equation)
    (schemeCartierMultiplicity_length C.X point equation hFinite)
    (originalSurfaceBaseIdeal C point) selfFinite green hGreen p q

/-- Local Cartier-frame invariance on the REAL arithmetic base, now
with the finite-place log residue norms determined by C.f. -/
theorem originalSurfacePrimePairKernel_frame_change
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (p q : Prime) :
    originalSurfacePrimePairKernel C point
        (schemeCartierUnitFrameChange C.X point equation unit)
        selfFinite green p q =
      originalSurfacePrimePairKernel C point equation selfFinite green p q := by
  exact schemeTotalArithmeticKernel_frame_change C.X point equation unit
    (originalSurfaceBaseIdeal C point) selfFinite green p q

/-- All original finite/infinite Weil coefficients can now be paired
using a kernel built from actual original-surface local ring quotients
and actual base-place ideals. Local Cartier unit changes preserve
this FULL pairing, not merely one local multiplicity. -/
theorem originalSurfaceArakelovPairing_frame_change
    (C : ProjectiveFlatRelativeCurve K)
    (point : Z → C.X)
    (equation : Prime → (z : Z) → C.X.presheaf.stalk (point z))
    (unit : Prime → (z : Z) → (C.X.presheaf.stalk (point z))ˣ)
    (selfFinite : Prime → ℝ)
    (green : Prime → Prime → NumberField.InfinitePlace K → ℝ)
    (degree : Prime → ℝ)
    (D E : FormalArakelovDivisor Prime (NumberField.InfinitePlace K)) :
    arakelovPairingReverse
      (originalSurfacePrimePairKernel C point
        (schemeCartierUnitFrameChange C.X point equation unit)
        selfFinite green) degree D E =
      arakelovPairingReverse
        (originalSurfacePrimePairKernel C point equation selfFinite green)
        degree D E := by
  exact schemeArakelovPairing_frame_change C.X point equation unit
    (originalSurfaceBaseIdeal C point) selfFinite green degree D E

end ArithCoh.Faltings.Calculus
