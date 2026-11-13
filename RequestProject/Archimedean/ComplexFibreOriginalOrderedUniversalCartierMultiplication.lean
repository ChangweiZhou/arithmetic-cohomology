import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInvertibleIdeal
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalTensorQuotient
import Mathlib.LinearAlgebra.TensorProduct.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Multiplication of the ORIGINAL universal ordered Cartier ideals

Crucial M2a: construct the ACTUAL multiplication map
    I1 ⊗ I2 → I1 I2
and prove it invertible locally when I1 is an invertible
Cartier ideal. Do NOT replace this by a tensor product of two
abstract rank-one modules unrelated to the original scheme.

Pinned Mathlib ALREADY supplies:
    Submodule.mulMap' I J : I ⊗[R] J →ₗ[R] I*J,
with literal formula x⊗y ↦ x*y and proven SURJECTIVITY.
This removes the need to reinvent an artificial multiplication.

We derive from the genuine regular Cartier equation I=(t)
a linear isomorphism J→(t)J given by literal multiplication
by t; prove INJECTIVITY using the regularity of t and
SURJECTIVITY using Ideal.mem_span_singleton_mul.

This works for EVERY J, not just another principal ideal,
and in particular on the doubled nonreduced diagonal.
Composing pinned regularPrincipalIdealEquiv and TensorProduct.lid
constructs a local tensor-product multiplication equivalence.

We then identify this equivalence WITH the actual Mathlib
Submodule.mulMap', using its literal tensor formula.
Thus the original multiplication is bijective, not merely
a convenient vector-space isomorphism of equal ranks.

Specializing to the TRUE affine section ideals I1(U),I2(U)
produces the missing sheaf-multiplication local isomorphism
input on every locally generated Cartier chart of the actual
relative total curve T.

Still needed: glue these canonical actual maps as a global
O_T-module sheaf isomorphism I1⊗I2≅(I1I2).toModules,
then identify the kernel of the genuine second insertion
with the product ideal.  Do not claim finite flatness yet.

Source only; no Lean/Lake/CI and no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct nonZeroDivisors

namespace ArithCoh.Archimedean

/-- Actual multiplication by a regular equation t, from J to
the literal ideal product (t)J. Surjectivity is obtained
from the PRODUCT ideal's membership theorem and is
valid when J contains t itself (the doubled diagonal). -/
noncomputable def regularCartierMultiplyIdeal
    (R : Type*) [CommRing R] (t : R) (J : Ideal R) :
    J →ₗ[R] (Ideal.span {t} * J) where
  toFun y := ⟨t * (y : R), by
    exact Ideal.mem_span_singleton_mul.mpr ⟨y, y.property, rfl⟩⟩
  map_add' x y := by
    apply Subtype.ext
    change t * ((x : R) + y) = t * x + t * y
    exact mul_add _ _ _
  map_smul' a x := by
    apply Subtype.ext
    change t * (a * (x : R)) = a * (t * x)
    ring

/-- Regularity makes the genuine multiplication injective.
It is not enough that t is merely nonzero or that J is
locally free at the collision point. -/
theorem regularCartierMultiplyIdeal_injective
    (R : Type*) [CommRing R] (t : R) (J : Ideal R)
    (ht : t ∈ nonZeroDivisors R) :
    Function.Injective (regularCartierMultiplyIdeal R t J) := by
  intro x y hxy
  apply Subtype.ext
  exact cartierLeftMultiplication_injective R t ht
    (congrArg (fun z : Ideal.span {t} * J => (z : R)) hxy)

/-- Every section of (t)J has the canonical form t*y
for some y in the ACTUAL ideal J, including when
the two universal ordered points coincide. -/
theorem regularCartierMultiplyIdeal_surjective
    (R : Type*) [CommRing R] (t : R) (J : Ideal R) :
    Function.Surjective (regularCartierMultiplyIdeal R t J) := by
  intro z
  obtain ⟨y, hy, heq⟩ :=
    (Ideal.mem_span_singleton_mul).mp z.property
  refine ⟨⟨y, hy⟩, ?_⟩
  apply Subtype.ext
  exact heq

/-- Actual non-zero-divisor Cartier multiplication, viewed
as a canonical isomorphism of modules over R. -/
noncomputable def regularCartierMultiplyIdealEquiv
    (R : Type*) [CommRing R] (t : R) (J : Ideal R)
    (ht : t ∈ nonZeroDivisors R) :
    J ≃ₗ[R] (Ideal.span {t} * J) :=
  LinearEquiv.ofBijective (regularCartierMultiplyIdeal R t J)
    ⟨regularCartierMultiplyIdeal_injective R t J ht,
      regularCartierMultiplyIdeal_surjective R t J⟩

/-- Actual target ideal-product identity when the FIRST ideal
has a true regular principal equation. This follows from
the literal equality of global ideal products. -/
theorem actualPrincipalIdeal_product_eq
    (R : Type*) [CommRing R] (I J : Ideal R)
    (t : R) (hI : I = Ideal.span {t}) :
    I * J = Ideal.span {t} * J := by
  rw [hI]

/-- The fundamental local original-section multiplication
isomorphism, defined with the ACTUAL ideal factors I and J.
The chosen regular Cartier equation constructs an inverse,
but the forward map can be proved to be the canonical
multiplication Submodule.mulMap' I J. -/
noncomputable def regularCartierIdealProductFrameIso
    (R : Type*) [CommRing R] (I J : Ideal R)
    (t : R) (ht : t ∈ nonZeroDivisors R)
    (hI : I = Ideal.span {t}) :
    (I ⊗[R] J) ≃ₗ[R] (I * J) :=
  ((TensorProduct.congr
      (VasiuICM.regularPrincipalIdealEquiv I ht hI).symm
      (LinearEquiv.refl R J)).trans
      (TensorProduct.lid R J)).trans
    ((regularCartierMultiplyIdealEquiv R t J ht).trans
      (LinearEquiv.ofEq _ _ (actualPrincipalIdeal_product_eq R I J t hI).symm))

/-- The local Cartier isomorphism has the SAME forward
map as the pinned literal multiplication Submodule.mulMap'
on original ideal elements. Thus it is independent of the
frame t, despite constructing its inverse from that frame. -/
theorem regularCartierIdealProductFrameIso_eq_mulMap
    (R : Type*) [CommRing R] (I J : Ideal R)
    (t : R) (ht : t ∈ nonZeroDivisors R)
    (hI : I = Ideal.span {t}) :
    (regularCartierIdealProductFrameIso R I J t ht hI).toLinearMap =
      Submodule.mulMap' I J := by
  apply TensorProduct.ext'
  intro x y
  apply Subtype.ext
  let e := VasiuICM.regularPrincipalIdealEquiv I ht hI
  have hx : ((e.symm x) : R) * t = (x : R) := by
    have h := congrArg (fun z : I => (z : R)) (e.apply_symm_apply x)
    simpa only [VasiuICM.regularPrincipalIdealEquiv_coe] using h
  change t * ((e.symm x) * (y : R)) = (x : R) * (y : R)
  calc
    t * ((e.symm x) * (y : R)) = ((e.symm x) * t) * (y : R) := by ring
    _ = (x : R) * (y : R) := by rw [hx]

/-- The ACTUAL pinned Mathlib ideal multiplication map,
not merely an alternate framed map, is bijective when
the first genuine ideal admits a regular Cartier equation. -/
theorem regularCartierIdealProductMulMap_bijective
    (R : Type*) [CommRing R] (I J : Ideal R)
    (t : R) (ht : t ∈ nonZeroDivisors R)
    (hI : I = Ideal.span {t}) :
    Function.Bijective (Submodule.mulMap' I J) := by
  rw [← regularCartierIdealProductFrameIso_eq_mulMap R I J t ht hI]
  exact (regularCartierIdealProductFrameIso R I J t ht hI).bijective

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- On every true original affine U with its GENUINE
first tautological Cartier equation, the actual original
multiplication I1(U)⊗I2(U)→I_D(U) is BIJECTIVE.
No point-separation or fibre-reducedness hypothesis. -/
theorem complexFibreOriginalOrderedAffineFirstCartier_mulMap_bijective
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (ht : t ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hI :
      complexFibreOriginalOrderedAffineFirstIdeal C σ U =
        Ideal.span {t}) :
    Function.Bijective (Submodule.mulMap'
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) :=
  regularCartierIdealProductMulMap_bijective
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    t ht hI

/-- The symmetric original ideal multiplication also is
bijective on every ACTUAL second-section Cartier chart.
The order of multiplication is kept literal for later
swap/Sym² and determinant sign checks. -/
theorem complexFibreOriginalOrderedAffineSecondCartier_mulMap_bijective
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (ht : t ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hI :
      complexFibreOriginalOrderedAffineSecondIdeal C σ U =
        Ideal.span {t}) :
    Function.Bijective (Submodule.mulMap'
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) :=
  regularCartierIdealProductMulMap_bijective
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    t ht hI

end ArithCoh.Archimedean
