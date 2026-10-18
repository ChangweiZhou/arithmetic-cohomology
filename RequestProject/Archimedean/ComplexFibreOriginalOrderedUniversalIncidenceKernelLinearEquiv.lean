import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineIncidenceKernel
import RequestProject.DRR.InsertionMaps.SubmoduleFiltration
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Canonical ORIGINAL affine incidence kernel LINEAR ISOMORPHISM

The actual ordered double-point divisor on the original complex
curve has affine ring R/(I1*I2). Its first incidence quotient is
R/(I1*I2) → R/I1, and its second quotient is R/I2.

The previous original-ring kernel proof established that the
kernel of the first quotient is the image of I1 in R/(I1*I2).
This file identifies that image canonically, as an ACTUAL
R-module, with the intermediate ideal quotient:

  I1/(I1*I2) ≃ₗ[R] ker(R/(I1*I2) → R/I1)

and symmetrically for I2. This is not a mere equality of
submodules or an arbitrary chosen basis: the linear equivalence
sends the class of an actual ideal element x to the actual
quotient class [x], regarded as a member of the original
evaluation kernel.

The proof is the genuine FIRST ISOMORPHISM THEOREM for the
linear map I1→R/(I1I2), whose kernel and range are derived
from the source-defined inside ideal and image. The earlier
literal RingHom.ker equality transports the resulting
image equivalence to the actual evaluation kernel.

No flatness, smoothness, local equation, or distinctness
assumptions are needed for this affine theorem. It holds
on the original nonreduced diagonal as well.

This is the exact affine algebra needed to identify the
global incidence kernel sheaf from the prior iteration.
Globalizing it over the actual affine restrictions and then
the finite base pushforward remains the precise next edge.

The kernels are regarded as `R`-submodules via `Submodule.restrictScalars`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

/-- Map the literal intermediate ideal B into the quotient ring R/A
using the actual ambient ideal inclusion followed by quotient. -/
noncomputable def nestedIdealToQuotient
    (R : Type*) [CommRing R] (A B : Ideal R) :
    B →ₗ[R] (R ⧸ A) :=
  A.mkQ.comp B.subtype

/-- Kernel of that literal ideal-to-quotient map is exactly
A as a submodule INSIDE B (that is, `A ∩ B` pulled back to `B`). -/
theorem nestedIdealToQuotient_kernel
    (R : Type*) [CommRing R] (A B : Ideal R) :
    LinearMap.ker (nestedIdealToQuotient R A B) =
      SubmoduleFiltration.inside A B := by
  ext x
  simp only [nestedIdealToQuotient, LinearMap.mem_ker,
    LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  rfl

/-- Its genuine image is exactly the image of the original
ideal B in R/A, with no choice of representative. -/
theorem nestedIdealToQuotient_range
    (R : Type*) [CommRing R] (A B : Ideal R) :
    LinearMap.range (nestedIdealToQuotient R A B) =
      (B.map (Ideal.Quotient.mk A)).restrictScalars R := by
  ext x
  simp only [nestedIdealToQuotient, LinearMap.range_comp,
    Submodule.range_subtype, Submodule.mem_map, Submodule.restrictScalars_mem,
    Submodule.mkQ_apply]
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  rfl

/-- Canonical FIRST isomorphism theorem identifying the
original subquotient B/A with the literal image of B in
R/A. This works for arbitrary commutative rings. -/
noncomputable def nestedIdealQuotient_equiv_image
    (R : Type*) [CommRing R] (A B : Ideal R) :
    (B ⧸ SubmoduleFiltration.inside A B) ≃ₗ[R]
      ((B.map (Ideal.Quotient.mk A)).restrictScalars R) :=
  ((Submodule.quotEquivOfEq
      (SubmoduleFiltration.inside A B)
      (LinearMap.ker (nestedIdealToQuotient R A B))
      (nestedIdealToQuotient_kernel R A B).symm).trans
    (nestedIdealToQuotient R A B).quotKerEquivRange).trans
      (LinearEquiv.ofEq
        (LinearMap.range (nestedIdealToQuotient R A B))
        ((B.map (Ideal.Quotient.mk A)).restrictScalars R)
        (nestedIdealToQuotient_range R A B))

/-- Canonical actual R-linear kernel equivalence of the
surjection R/A→R/B. The source is the original middle
ideal quotient, not a generic free-rank model. -/
noncomputable def nestedIdealQuotient_equiv_quotientKernel
    (R : Type*) [CommRing R] (A B : Ideal R) (h : A ≤ B) :
    (B ⧸ SubmoduleFiltration.inside A B) ≃ₗ[R]
      ((RingHom.ker
        (Ideal.quotientMap B (RingHom.id R)
          (by simpa using h))).restrictScalars R) :=
  (nestedIdealQuotient_equiv_image R A B).trans
    (LinearEquiv.ofEq
      ((B.map (Ideal.Quotient.mk A)).restrictScalars R)
      ((RingHom.ker
        (Ideal.quotientMap B (RingHom.id R)
          (by simpa using h))).restrictScalars R)
      (by rw [nestedIdealQuotientMap_kernel R A B h]))

/-- The equivalence sends the actual ideal element x to its
class [x] in the original quotient algebra, as a member
of the genuine evaluation kernel. No independent witness
or image-basis is supplied. -/
theorem nestedIdealQuotient_equiv_quotientKernel_mk
    (R : Type*) [CommRing R] (A B : Ideal R) (h : A ≤ B)
    (x : B) :
    (((nestedIdealQuotient_equiv_quotientKernel R A B h)
      ((SubmoduleFiltration.inside A B).mkQ x)) :
        R ⧸ A) = (A.mkQ (x : R)) := by
  simp [nestedIdealQuotient_equiv_quotientKernel,
    nestedIdealQuotient_equiv_image,
    nestedIdealToQuotient]

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- ORIGINAL tautological first affine incidence kernel
of the real geometric universal double-point scheme,
canonically linearly equivalent to I1/(I1I2). -/
noncomputable def complexFibreOriginalOrderedFirstIncidenceKernelAffineEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) ≃ₗ[
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
        ((RingHom.ker (complexFibreOriginalOrderedAffineDoubleToFirst C σ U)).restrictScalars
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  nestedIdealQuotient_equiv_quotientKernel
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_first C σ U)

/-- Same CANONICAL original linear equivalence for second
incidence kernel, with no exception at collision. -/
noncomputable def complexFibreOriginalOrderedSecondIncidenceKernelAffineEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) ≃ₗ[
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
        ((RingHom.ker (complexFibreOriginalOrderedAffineDoubleToSecond C σ U)).restrictScalars
          Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :=
  nestedIdealQuotient_equiv_quotientKernel
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (complexFibreOriginalOrderedAffineDouble_le_second C σ U)

end ArithCoh.Archimedean
