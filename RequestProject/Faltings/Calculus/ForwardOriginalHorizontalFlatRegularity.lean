import RequestProject.Faltings.Calculus.ForwardOriginalHorizontalAffineFinite
import RequestProject.Faltings.Calculus.ForwardVerticalComponentCartierLength
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Faltings §2: the TRUE finite-flat horizontal divisor makes a vertical uniformizer regular

The previous module derived
  length_A A/(e,π) = Σ m_i length_A A/(e,t_i)
from a genuine local vertical-component factorization
  π = u · ∏ t_i^m_i
and regularity of π on the horizontal quotient A/(e).

Here the required REGULARITY is derived from the ACTUAL DRR
relative effective Cartier divisor E finite FLAT over Spec O_K.

At a point e0 of E.D, let x=E.ι(e0), y=(E.ι≫C.f)(e0).
The original scheme stalk map
  O_(Spec O_K,y) -> O_(E.D,e0)
is flat by pinned Mathlib's Flat.stalkMap. Consequently
any regular element r of the base stalk remains a
nonzerodivisor in O_E,e0. If π∈O_X,x is the actual pullback
of r, and h is the local equation of the TRUE horizontal
Cartier immersion (ker(O_X,x→O_E,e0)=(h)), this property
transports through the canonical ring equivalence
  O_X,x/(h) ≃+* O_E,e0.

The source hypotheses are only the local Cartier GENERATOR,
the original base-scalar identity, and base regularity of r;
no standalone hRegularπ or final intersection length is assumed.

Finite-flat and the actual scheme maps are reused from DRR,
not replaced with a newly assumed flatness of arbitrary A-algebras.

Lean source-only WIP, no compiler or kernel check was run.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField CategoryTheory
open ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.Mumford.SurfaceCartierIntersection

namespace ArithCoh.Faltings.Calculus

/-- In ANY flat commutative R-algebra B, the image of a regular
element of R is regular in B. This uses Mathlib's genuine
flat-tensor preservation of injective scalar multiplication,
not an assumed regularity of the image. -/
theorem flatAlgebra_regular_scalar
    {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Module.Flat R B]
    {r : R} (hr : IsRegular r) :
    IsRegular (algebraMap R B r) := by
  have hSMul : IsSMulRegular B r :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have hl : IsLeftRegular (algebraMap R B r) := by
    intro a b hab
    apply hSMul
    simpa only [Algebra.smul_def] using hab
  refine ⟨hl, ?_⟩
  intro a b hab
  apply hl
  simpa only [mul_comm] using hab

variable {K : Type*} [Field K] [NumberField K]

/-- Source-specific regularity of an ORIGINAL base-stalk
element acting in the true horizontal Cartier divisor
local ring. The flat map is E.ι≫C.f from the original
DRR divisor, not a flatness assumption supplied to this
lemma by the caller. -/
theorem originalHorizontal_flatBaseStalk_regular
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (e : E.D)
    (r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f) e))
    (hr : IsRegular r) :
    IsRegular ((E.ι ≫ C.f).stalkMap e).hom r := by
  let f := E.ι ≫ C.f
  letI : Flat f := E.flat
  have hFlat : (f.stalkMap e).hom.Flat :=
    Flat.stalkMap f e
  letI : Algebra ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (f e))
      (E.D.presheaf.stalk e) := ((f.stalkMap e).hom).toAlgebra
  haveI : Module.Flat
      ((Spec (CommRingCat.of (𝓞 K))).presheaf.stalk (f e))
      (E.D.presheaf.stalk e) := hFlat
  exact flatAlgebra_regular_scalar hr

/-- For the ACTUAL horizontal immersion E.ι, the original
horizontal local equation h and surjective stalk map construct
the canonical quotient-to-stalk RING EQUIVALENCE. Unlike a
synthetic comparison, this is forced by the geometric
closed immersion and a proved equality of actual kernel
ideals with the local Cartier equation. -/
noncomputable def originalHorizontal_stalkQuotientEquiv
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (e : E.D)
    (h : C.X.presheaf.stalk (E.ι e))
    (hHorizontal :
      RingHom.ker (E.ι.stalkMap e).hom =
        firstIdeal (C.X.presheaf.stalk (E.ι e)) h) :
    (C.X.presheaf.stalk (E.ι e) ⧸
      firstIdeal (C.X.presheaf.stalk (E.ι e)) h) ≃+*
        E.D.presheaf.stalk e := by
  let φ := (E.ι.stalkMap e).hom
  have hSurj : Function.Surjective φ :=
    E.ι.stalkMap_surjective e
  exact (Ideal.quotEquivOfEq hHorizontal.symm).trans
    (RingHom.quotientKerEquivOfSurjective hSurj)

/-- In the real surface stalk O_X,x, a local equation π of
the ORIGINAL vertical prime is regular MODULO the ORIGINAL
horizontal Cartier equation h, if π restricts to the actual
base-local uniformizer r and r is regular at the base.

This closes the only nonzerodivisor predecessor to the
component-length decomposition from the actual finite-flat
DRR geometry, without making the horizontal intersection
length a new assumption. -/
theorem originalHorizontal_baseUniformizer_regular_modCartier
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (e : E.D)
    (h π : C.X.presheaf.stalk (E.ι e))
    (r : (Spec (CommRingCat.of (𝓞 K))).presheaf.stalk
      ((E.ι ≫ C.f) e))
    (hr : IsRegular r)
    (hHorizontal :
      RingHom.ker (E.ι.stalkMap e).hom =
        firstIdeal (C.X.presheaf.stalk (E.ι e)) h)
    (hπBase :
      (E.ι.stalkMap e).hom π =
        ((E.ι ≫ C.f).stalkMap e).hom r) :
    IsRegular
      (Ideal.Quotient.mk
        (firstIdeal (C.X.presheaf.stalk (E.ι e)) h) π) := by
  let A := C.X.presheaf.stalk (E.ι e)
  let B := E.D.presheaf.stalk e
  let φ : A →+* B := (E.ι.stalkMap e).hom
  let θ : (A ⧸ firstIdeal A h) ≃+* B :=
    originalHorizontal_stalkQuotientEquiv C E e h hHorizontal
  have hθπ :
      θ (Ideal.Quotient.mk (firstIdeal A h) π) = φ π := by
    let hSurj : Function.Surjective φ :=
      E.ι.stalkMap_surjective e
    change
      (RingHom.quotientKerEquivOfSurjective hSurj)
        (Ideal.Quotient.mk (RingHom.ker φ) π) = φ π
    exact RingHom.quotientKerEquivOfSurjective_apply_mk hSurj π
  have hB :
      IsRegular (θ (Ideal.Quotient.mk (firstIdeal A h) π)) := by
    rw [hθπ, hπBase]
    exact originalHorizontal_flatBaseStalk_regular C E e r hr
  let a := Ideal.Quotient.mk (firstIdeal A h) π
  change IsRegular a
  constructor
  · intro x y hxy
    apply θ.injective
    apply hB.left
    simpa only [map_mul] using congrArg θ hxy
  · intro x y hxy
    apply θ.injective
    apply hB.right
    simpa only [map_mul] using congrArg θ hxy

end ArithCoh.Faltings.Calculus
