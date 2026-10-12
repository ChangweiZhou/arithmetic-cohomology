import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalCartierTransitions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Original universal double divisor: genuine affine restriction/filtration squares

The actual original global sheaf ideal I_D = I1 * I2 has a
built-in but geometrically IMPORTANT property:
on affine inclusions U⊆V of the true original relative total
curve T, the ideal restrictions are the extension along the
genuine presheaf section-restriction homomorphism.

This file constructs ORIGINAL ring quotient restrictions for
the three genuine closed subschemes D, s1(B), s2(B), and
the two canonical quotient projections

    O_T/I_D → O_T/I1,
    O_T/I_D → O_T/I2.

It proves that BOTH actual quotient projections commute with
ALL original affine-open restrictions, rather than treating the
earlier local exact-row squares as independent abstract module
diagrams. This supplies a concrete presheaf-naturality
predecessor for the sheaf quotient I1/(I1 I2), including the
nonreduced diagonal.

The next missing edge is NATURALITY of the Cartier multiplication
linear equivalence across changing regular generators t_U and t_V,
with the genuine restriction unit. Only then may one assemble
I1/(I1 I2) ≅ (s2)_*(s2^* I1) as actual sheaf modules and prove
the rank-two finite-flat quotient over B.

Source only, not kernel checked; no compilation or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- For a genuine ideal sheaf on a scheme, the original
structure-sheaf restriction induces a ring map of actual
affine quotient rings. The necessary ideal inclusion is
Mathlib's proved IdealSheafData.ideal_le_comap_ideal,
not a new hypothesis. -/
noncomputable def originalAffineIdealQuotientRestriction
    (X : Scheme) (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V) :
    (Γ(X, V) ⧸ I.ideal V) →+*
      (Γ(X, U) ⧸ I.ideal U) :=
  Ideal.quotientMap (I.ideal U)
    (X.presheaf.map (homOfLE h).op).hom
    (I.ideal_le_comap_ideal h)

/-- The restriction acts on a quotient class by restricting
its ACTUAL original sheaf section. -/
theorem originalAffineIdealQuotientRestriction_mk
    (X : Scheme) (I : X.IdealSheafData)
    {U V : X.affineOpens} (h : U ≤ V)
    (r : Γ(X, V)) :
    originalAffineIdealQuotientRestriction X I h
      (Ideal.Quotient.mk (I.ideal V) r) =
    Ideal.Quotient.mk (I.ideal U)
      ((X.presheaf.map (homOfLE h).op).hom r) := by
  exact Ideal.quotientMap_mk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Restriction for the true original GLOBAL ORDERED DOUBLE
closed subscheme's quotient ring on arbitrary affine overlaps. -/
noncomputable def complexFibreOriginalOrderedAffineDoubleQuotientRestriction
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) ⧸
      complexFibreOriginalOrderedAffineDoubleIdeal C σ V) →+*
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U) :=
  originalAffineIdealQuotientRestriction
    (complexFibreOriginalOrderedDoubleTotal C σ)
    (complexFibreOriginalOrderedDoubleIdeal C σ) h

/-- Restriction for the actual FIRST tautological section
closed subscheme over the original ordered parameter B. -/
noncomputable def complexFibreOriginalOrderedAffineFirstQuotientRestriction
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) ⧸
      complexFibreOriginalOrderedAffineFirstIdeal C σ V) →+*
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineFirstIdeal C σ U) :=
  originalAffineIdealQuotientRestriction
    (complexFibreOriginalOrderedDoubleTotal C σ)
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker h

/-- Restriction for the actual SECOND tautological section,
without assuming the two tautological points are disjoint. -/
noncomputable def complexFibreOriginalOrderedAffineSecondQuotientRestriction
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, V) ⧸
      complexFibreOriginalOrderedAffineSecondIdeal C σ V) →+*
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineSecondIdeal C σ U) :=
  originalAffineIdealQuotientRestriction
    (complexFibreOriginalOrderedDoubleTotal C σ)
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker h

/-- Actual ring quotient projection for the source-defined
inclusion I_D=I1 I2⊆I1, at one ORIGINAL affine open. -/
noncomputable def complexFibreOriginalOrderedAffineDoubleToFirst
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U) →+*
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineFirstIdeal C σ U) :=
  Ideal.quotientMap (complexFibreOriginalOrderedAffineFirstIdeal C σ U)
    (RingHom.id Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (by
      simpa using complexFibreOriginalOrderedAffineDouble_le_first C σ U)

/-- Symmetric actual original projection O_T/I_D→O_T/I2. -/
noncomputable def complexFibreOriginalOrderedAffineDoubleToSecond
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineDoubleIdeal C σ U) →+*
    (Γ(complexFibreOriginalOrderedDoubleTotal C σ, U) ⧸
      complexFibreOriginalOrderedAffineSecondIdeal C σ U) :=
  Ideal.quotientMap (complexFibreOriginalOrderedAffineSecondIdeal C σ U)
    (RingHom.id Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (by
      simpa using complexFibreOriginalOrderedAffineDouble_le_second C σ U)

/-- The ORIGINAL quotient projection to the FIRST section
COMMUTES WITH ANY actual affine restriction. No independent
natural isomorphism is postulated. -/
theorem complexFibreOriginalOrderedAffineFirstRestrictionSquare
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    (complexFibreOriginalOrderedAffineDoubleToFirst C σ V) ≫
      (complexFibreOriginalOrderedAffineFirstQuotientRestriction C σ h) =
    (complexFibreOriginalOrderedAffineDoubleQuotientRestriction C σ h) ≫
      (complexFibreOriginalOrderedAffineDoubleToFirst C σ U) := by
  apply RingHom.ext
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [RingHom.coe_comp, Function.comp_apply,
    complexFibreOriginalOrderedAffineDoubleToFirst,
    complexFibreOriginalOrderedAffineFirstQuotientRestriction,
    complexFibreOriginalOrderedAffineDoubleQuotientRestriction,
    originalAffineIdealQuotientRestriction,
    Ideal.quotientMap_mk, RingHom.id_apply]

/-- The other ORIGINAL quotient projection commutes with
the same actual affine restrictions, including the diagonal. -/
theorem complexFibreOriginalOrderedAffineSecondRestrictionSquare
    {U V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens}
    (h : U ≤ V) :
    (complexFibreOriginalOrderedAffineDoubleToSecond C σ V) ≫
      (complexFibreOriginalOrderedAffineSecondQuotientRestriction C σ h) =
    (complexFibreOriginalOrderedAffineDoubleQuotientRestriction C σ h) ≫
      (complexFibreOriginalOrderedAffineDoubleToSecond C σ U) := by
  apply RingHom.ext
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [RingHom.coe_comp, Function.comp_apply,
    complexFibreOriginalOrderedAffineDoubleToSecond,
    complexFibreOriginalOrderedAffineSecondQuotientRestriction,
    complexFibreOriginalOrderedAffineDoubleQuotientRestriction,
    originalAffineIdealQuotientRestriction,
    Ideal.quotientMap_mk, RingHom.id_apply]

end ArithCoh.Archimedean
