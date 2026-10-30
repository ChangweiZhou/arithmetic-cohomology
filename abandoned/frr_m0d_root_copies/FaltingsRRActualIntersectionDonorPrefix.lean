module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.IsPrincipal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/- Private exact declaration cut for the actual-prime application.
All declaration bodies below are copied unchanged from the frozen original
owners recorded in the manifest. No new geometric premise or pairing. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry
namespace ArithCoh.Mumford.SurfaceCartierIntersection
variable (A : Type*) [CommRing A]
abbrev intersectionIdeal (f g : A) : Ideal A := Ideal.span {f, g}

abbrev IntersectionRing (f g : A) := A ⧸ intersectionIdeal A f g

end ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus
open ArithCoh.Mumford.SurfaceCartierIntersection
variable (A : Type*) [CommRing A]
abbrev finiteCartierIntersectionAlgebra (f g : A) : Type _ :=
  IntersectionRing A f g

noncomputable def finiteCartierIntersectionLength (f g : A) : ℕ∞ :=
  Module.length A (finiteCartierIntersectionAlgebra A f g)

noncomputable def finiteCartierIntersectionAt
    (X : Scheme) (x : X) (f g : X.presheaf.stalk x) : ℕ∞ :=
  finiteCartierIntersectionLength (X.presheaf.stalk x) f g

noncomputable def surfacePointResidueCard
    (X : Scheme) (x : X) : ℕ :=
  Nat.card (X.presheaf.stalk x ⧸
    IsLocalRing.maximalIdeal (X.presheaf.stalk x))

variable {Prime Z : Type*} [Fintype Prime] [DecidableEq Prime] [Fintype Z]
abbrev schemeCartierStalkIdeals (X : Scheme) (point : Z → X) :=
  Prime → (z : Z) → Ideal (X.presheaf.stalk (point z))

noncomputable def schemeCartierEquationOfIdeal
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p : Prime) (z : Z) : X.presheaf.stalk (point z) := by
  letI : (ideals p z).IsPrincipal := hPrincipal p z
  exact Submodule.IsPrincipal.generator (ideals p z)

theorem schemeCartierEquationOfIdeal_span
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p : Prime) (z : Z) :
    Ideal.span {schemeCartierEquationOfIdeal X point ideals hPrincipal p z} =
      ideals p z := by
  letI : (ideals p z).IsPrincipal := hPrincipal p z
  exact Submodule.IsPrincipal.span_singleton_generator (ideals p z)

theorem schemeCartierPairIdeal_eq_sup
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation : ∀ p z, Ideal.span {equation p z} = ideals p z)
    (p q : Prime) (z : Z) :
    intersectionIdeal (X.presheaf.stalk (point z))
        (equation p z) (equation q z) =
      ideals p z ⊔ ideals q z := by
  change Ideal.span {equation p z, equation q z} =
    ideals p z ⊔ ideals q z
  rw [Ideal.span_insert, hEquation p z, hEquation q z]

noncomputable def schemeCartierIdealIntersectionLength
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (p q : Prime) (z : Z) : ℕ∞ :=
  Module.length (X.presheaf.stalk (point z))
    ((X.presheaf.stalk (point z)) ⧸ (ideals p z ⊔ ideals q z))

theorem schemeCartierIdealIntersectionLength_eq
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (equation : Prime → (z : Z) → X.presheaf.stalk (point z))
    (hEquation : ∀ p z, Ideal.span {equation p z} = ideals p z)
    (p q : Prime) (z : Z) :
    finiteCartierIntersectionAt X (point z)
        (equation p z) (equation q z) =
      schemeCartierIdealIntersectionLength X point ideals p q z := by
  change
    Module.length (X.presheaf.stalk (point z))
      ((X.presheaf.stalk (point z)) ⧸
        intersectionIdeal (X.presheaf.stalk (point z))
          (equation p z) (equation q z)) =
    Module.length (X.presheaf.stalk (point z))
      ((X.presheaf.stalk (point z)) ⧸ (ideals p z ⊔ ideals q z))
  rw [schemeCartierPairIdeal_eq_sup X point ideals equation hEquation p q z]

theorem schemeCartierEquationOfIdeal_length
    (X : Scheme) (point : Z → X)
    (ideals : schemeCartierStalkIdeals (Prime := Prime) X point)
    (hPrincipal : ∀ p z, (ideals p z).IsPrincipal)
    (p q : Prime) (z : Z) :
    finiteCartierIntersectionAt X (point z)
        (schemeCartierEquationOfIdeal X point ideals hPrincipal p z)
        (schemeCartierEquationOfIdeal X point ideals hPrincipal q z) =
      schemeCartierIdealIntersectionLength X point ideals p q z := by
  exact schemeCartierIdealIntersectionLength_eq
    X point ideals
    (schemeCartierEquationOfIdeal X point ideals hPrincipal)
    (schemeCartierEquationOfIdeal_span X point ideals hPrincipal)
    p q z

theorem schemeCartierIdealIntersectionLength_symm
    {X : Scheme} {Z : Type*}
    (point : Z → X)
    (ideals : Prime → (z : Z) → Ideal (X.presheaf.stalk (point z)))
    (p q : Prime) (z : Z) :
    schemeCartierIdealIntersectionLength X point ideals p q z =
      schemeCartierIdealIntersectionLength X point ideals q p z := by
  unfold schemeCartierIdealIntersectionLength
  rw [sup_comm]

end ArithCoh.Faltings.Calculus
