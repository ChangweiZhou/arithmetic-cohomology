import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineQuotientEquiv
import Mathlib.RingTheory.Ideal.Operations

/-!
# Genuine original universal double-point Cartier-frame transition units

For the TRUE two tautological section ideals I1,I2 on the original
relative curve T over its ordered pair base B, each smooth Cartier
chart admits a regular local generator.  To turn the quotient
I1/(I1I2) into a GLOBALLY defined line on the second section,
one must prove that its comparison with O_T/I2 changes by
EXACTLY the transition unit of I1, not by an arbitrary scalar.

Over a commutative ring, two generators t,t' of the SAME principal
ideal (with t a non-zero-divisor) differ by a UNIQUE UNIT u:
    t' = u*t.
We prove the unit's existence using actual ideal membership in
both directions, then regular cancellation. We prove uniqueness
and a three-frame unit cocycle. These work over nonreduced and
zero-divisor rings as long as t itself is regular, which is the
appropriate relative Cartier condition at collision.

The first and second original universal section ideal transitions
are then instantiated on their ACTUAL affine section rings and
their ACTUAL section ideal sheaves, rather than assumed local
coordinate changes.

This closes same-open unit transition and cocycle algebra.
It does NOT claim the still-missing sheaf gluing across distinct
affine opens, identification with (s2)_*(s2^*I1), global
rank-two finite flatness, or any metric/determinant isometry.

Source only. No Lean/Lake/CI or branch creation.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- Two actual generators of the same principal ideal differ by
a unit when the first generator is REGULAR.  A mere equality of
principal ideals with zero-divisor generators would not suffice. -/
theorem regularPrincipalGenerators_exists_unit
    (R : Type*) [CommRing R] (t t' : R)
    (ht : Function.Injective (fun r : R => t * r))
    (hIdeal : Ideal.span {t} = Ideal.span {t'}) :
    ∃ u : Rˣ, t' = (u : R) * t := by
  have ht'_mem : t' ∈ Ideal.span {t} := by
    rw [hIdeal]
    exact Ideal.mem_span_singleton_self t'
  have ht_mem : t ∈ Ideal.span {t'} := by
    rw [← hIdeal]
    exact Ideal.mem_span_singleton_self t
  obtain ⟨u, hu⟩ := (Ideal.mem_span_singleton').mp ht'_mem
  obtain ⟨v, hv⟩ := (Ideal.mem_span_singleton').mp ht_mem
  have huv : u * v = 1 := by
    apply ht
    calc
      t * (u * v) = v * (u * t) := by ring
      _ = v * t' := by rw [hu]
      _ = t := hv
      _ = t * 1 := (mul_one t).symm
  have hvu : v * u = 1 := by
    simpa only [mul_comm v u] using huv
  let e : Rˣ := ⟨u, v, huv, hvu⟩
  exact ⟨e, hu.symm⟩

/-- A regular local equation has UNIQUE change-of-generator
unit; this is what ensures there is no untracked frame scalar. -/
theorem regularPrincipalGenerators_unit_unique
    (R : Type*) [CommRing R] (t t' : R)
    (ht : Function.Injective (fun r : R => t * r))
    (u v : Rˣ)
    (hu : t' = (u : R) * t)
    (hv : t' = (v : R) * t) :
    u = v := by
  apply Units.ext
  apply ht
  calc
    t * (u : R) = (u : R) * t := mul_comm _ _
    _ = t' := hu.symm
    _ = (v : R) * t := hv
    _ = t * (v : R) := mul_comm _ _

/-- Genuine three-frame Cartier unit cocycle. The orientation
is t2 = u12*t1, t3 = u23*t2, so u13 = u23*u12.
There is no determinant-normalization assumption. -/
theorem regularPrincipalGenerators_unit_cocycle
    (R : Type*) [CommRing R] (t1 t2 t3 : R)
    (ht1 : Function.Injective (fun r : R => t1 * r))
    (u12 u23 u13 : Rˣ)
    (h12 : t2 = (u12 : R) * t1)
    (h23 : t3 = (u23 : R) * t2)
    (h13 : t3 = (u13 : R) * t1) :
    u13 = u23 * u12 := by
  apply regularPrincipalGenerators_unit_unique R t1 t3 ht1
    u13 (u23 * u12) h13
  calc
    t3 = (u23 : R) * t2 := h23
    _ = (u23 : R) * ((u12 : R) * t1) := by rw [h12]
    _ = ((u23 * u12 : Rˣ) : R) * t1 := by simp [mul_assoc]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The first ACTUAL original universal tautological section's
Cartier ideal sheaf determines an invertible same-open frame
transition, whenever two locally produced regular generators
represent the same true section ideal. -/
theorem complexFibreOriginalOrderedFirstCartier_sameOpenUnit
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t t' : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (ht : t ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (h1 :
      complexFibreOriginalOrderedAffineFirstIdeal C σ U =
        Ideal.span {t})
    (h2 :
      complexFibreOriginalOrderedAffineFirstIdeal C σ U =
        Ideal.span {t'}) :
    ∃ u : (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))ˣ,
      t' = (u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * t := by
  exact regularPrincipalGenerators_exists_unit
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    t t' (cartierLeftMultiplication_injective
      (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) t ht)
    (h1.symm.trans h2)

/-- The corresponding genuine SECOND universal section ideal
also has a uniquely determined invertible frame change on
every true original affine open. -/
theorem complexFibreOriginalOrderedSecondCartier_sameOpenUnit
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t t' : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (ht : t ∈ nonZeroDivisors
      Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (h1 :
      complexFibreOriginalOrderedAffineSecondIdeal C σ U =
        Ideal.span {t})
    (h2 :
      complexFibreOriginalOrderedAffineSecondIdeal C σ U =
        Ideal.span {t'}) :
    ∃ u : (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))ˣ,
      t' = (u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * t := by
  exact regularPrincipalGenerators_exists_unit
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    t t' (cartierLeftMultiplication_injective
      (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) t ht)
    (h1.symm.trans h2)

end ArithCoh.Archimedean
