import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalLocalQuotient
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Genuine original ordered double-point affine quotient LINEAR EQUIVALENCE

Previous source constructs the actual universal ordered divisor
D = V(I1 I2) on T = X_C × B, with tautological section ideals I1,I2.
It produces regular Cartier equations for I1 and I2 locally over
the original true smooth relative family, including diagonal points.

This file upgrades elementary membership cancellation into a real
linear equivalence, with the exact intermediate quotient modules
of the **original** universal double-point affine filtration:

    O_T(U)/I2(U) ≃ I1(U)/(I1 I2)(U),

when I1(U)=(t) for an actual regular local Cartier generator t.
The map is the actual class of r ↦ t r, and its kernel and
surjectivity are *proved*, not assumed. The symmetric statement
handles reversal of order.

This is a local original-geometric instance of the sheaf
identification I1/(I1 I2) ≅ (s2)_*(s2^*I1), not the sheaf
identification itself: smooth curve charts may change t by a
unit, and the coefficient transition must be shown compatible
with the actual ideal-sheaf restriction maps. Neither finite
flatness over B nor the determinant insertion is claimed here.

Source-only; no Lean/Lake, compiler, workflow, or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

/-- Actual multiplication into a principal ideal, with no
invertibility or regularity assumption on the generator. -/
noncomputable def principalCartierToIdeal
    (R : Type*) [CommRing R] (t : R) :
    R →ₗ[R] (Ideal.span {t} : Ideal R) where
  toFun r := ⟨t * r, by
    rw [Ideal.mem_span_singleton']
    exact ⟨r, by ring⟩⟩
  map_add' r s := by
    apply Subtype.ext
    change t * (r + s) = t * r + t * s
    exact mul_add t r s
  map_smul' a r := by
    apply Subtype.ext
    change t * (a * r) = a * (t * r)
    ring

/-- The concrete quotient map sends r to the class of the
ORIGINAL Cartier multiple t*r in I1/(I1 I2). -/
noncomputable def principalCartierQuotientMap
    (R : Type*) [CommRing R] (t : R) (J : Ideal R) :
    R →ₗ[R]
      ((Ideal.span {t} : Ideal R) ⧸
        SubmoduleFiltration.inside
          (Ideal.span {t} * J) (Ideal.span {t})) :=
  (SubmoduleFiltration.inside
    (Ideal.span {t} * J) (Ideal.span {t})).mkQ.comp
      (principalCartierToIdeal R t)

/-- On a true local Cartier frame, this multiplication/quotient
map has precisely the SECOND point ideal as its kernel.
The proof uses product membership plus regularity; it is
valid when the two sections coincide. -/
theorem principalCartierQuotientMap_ker
    (R : Type*) [CommRing R] (t : R) (J : Ideal R)
    (ht : Function.Injective (fun r : R => t * r)) :
    LinearMap.ker (principalCartierQuotientMap R t J) = J := by
  ext r
  rw [LinearMap.mem_ker]
  change (SubmoduleFiltration.inside
      (Ideal.span {t} * J) (Ideal.span {t})).mkQ
      (principalCartierToIdeal R t r) = 0 ↔ r ∈ J
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change t * r ∈ Ideal.span {t} * J ↔ r ∈ J
  exact principalCartierProduct_mem_iff R J t r ht

/-- Surjectivity is not a formal parameter: every class in
I1/(I1 I2) has a representative in I1=(t), hence is the class
of some t*r. No point-separation hypothesis is used. -/
theorem principalCartierQuotientMap_surjective
    (R : Type*) [CommRing R] (t : R) (J : Ideal R) :
    Function.Surjective (principalCartierQuotientMap R t J) := by
  intro q
  obtain ⟨a, rfl⟩ :=
    (SubmoduleFiltration.inside
      (Ideal.span {t} * J) (Ideal.span {t})).mkQ_surjective q
  obtain ⟨r, hr⟩ := (Ideal.mem_span_singleton').mp a.property
  refine ⟨r, ?_⟩
  change (SubmoduleFiltration.inside
      (Ideal.span {t} * J) (Ideal.span {t})).mkQ
      (principalCartierToIdeal R t r) =
    (SubmoduleFiltration.inside
      (Ideal.span {t} * J) (Ideal.span {t})).mkQ a
  have h : principalCartierToIdeal R t r = a := by
    apply Subtype.ext
    change t * r = (a : R)
    simpa [mul_comm] using hr
  rw [h]

/-- The *actual* local extension quotient is linearly
isomorphic to R/J. This is the composite of the proved
kernel equality and Mathlib's first isomorphism theorem for
surjective linear maps. In particular its class formula is
determined by genuine Cartier multiplication, not by a
chosen rank-one abstract proxy. -/
noncomputable def principalCartierQuotientEquiv
    (R : Type*) [CommRing R] (t : R) (J : Ideal R)
    (ht : Function.Injective (fun r : R => t * r)) :
    (R ⧸ J) ≃ₗ[R]
      ((Ideal.span {t} : Ideal R) ⧸
        SubmoduleFiltration.inside
          (Ideal.span {t} * J) (Ideal.span {t})) :=
  (Submodule.quotEquivOfEq J
      (LinearMap.ker (principalCartierQuotientMap R t J))
      (principalCartierQuotientMap_ker R t J ht).symm).trans
    ((principalCartierQuotientMap R t J).quotKerEquivOfSurjective
      (principalCartierQuotientMap_surjective R t J))

/-- The equivalence carries the class of a genuine ambient
section r to the class of its Cartier multiple t*r in
the first ideal modulo the actual product ideal. -/
theorem principalCartierQuotientEquiv_mk
    (R : Type*) [CommRing R] (t : R) (J : Ideal R)
    (ht : Function.Injective (fun r : R => t * r))
    (r : R) :
    principalCartierQuotientEquiv R t J ht (Submodule.Quotient.mk r) =
      (SubmoduleFiltration.inside
        (Ideal.span {t} * J) (Ideal.span {t})).mkQ
        (principalCartierToIdeal R t r) := by
  unfold principalCartierQuotientEquiv
  rw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual original double-point sheaf ideal gives this
affine LINEAR EQUIVALENCE over the true original total
curve, conditional only on its local Cartier frame.
All ideals and quotient modules in the statement are literal
evaluations of the global original section ideals. -/
noncomputable def complexFibreOriginalOrderedAffineFirstQuotientEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hCartier :
      complexFibreOriginalOrderedAffineFirstIdeal C σ U =
        Ideal.span {t})
    (ht : Function.Injective
      (fun r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) => t * r)) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineSecondIdeal C σ U) ≃ₗ[
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
        SubmoduleFiltration.inside
          (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
          (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) := by
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul, hCartier]
  exact principalCartierQuotientEquiv
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    t (complexFibreOriginalOrderedAffineSecondIdeal C σ U) ht

/-- The reverse real original relative insertion likewise
identifies I2/(I1 I2) with O_T/I1 on the same actual
affine scheme, even along the diagonal. -/
noncomputable def complexFibreOriginalOrderedAffineSecondQuotientEquiv
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hCartier :
      complexFibreOriginalOrderedAffineSecondIdeal C σ U =
        Ideal.span {t})
    (ht : Function.Injective
      (fun r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) => t * r)) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineFirstIdeal C σ U) ≃ₗ[
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)]
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
        SubmoduleFiltration.inside
          (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
          (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) := by
  rw [complexFibreOriginalOrderedAffineDouble_eq_mul_swap, hCartier]
  exact principalCartierQuotientEquiv
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    t (complexFibreOriginalOrderedAffineFirstIdeal C σ U) ht

end ArithCoh.Archimedean
