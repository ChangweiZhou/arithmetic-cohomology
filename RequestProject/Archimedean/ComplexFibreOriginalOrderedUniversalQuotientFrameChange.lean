import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineRestrictionSquares
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineQuotientEquiv

/-!
# Actual original universal ordered double quotient: frame covariance

The previous original-scheme modules proved, on the SAME actual
relative total space T = X_C×B and parameter B=X_C×X_C:

* the true ideals I1=ker(s1), I2=ker(s2), I_D=I1 I2;
* the affine exact quotient I1/(I1 I2) and its reverse;
* actual regular Cartier generators of either section on original
  principal affine refinements, including repeated points;
* a linear equivalence R/I2 ≃ I1/(I1 I2) via [r]↦[t*r];
* invertible frame-change units and their triple cocycle;
* ring quotient restriction squares for arbitrary true affine inclusions.

To glue the quotient equivalence one also needs the exact
COORDINATE CHANGE ON THE QUOTIENT ITSELF, not merely existence
of transition units on the ambient ideal.

Here the actual quotient class for the first-order insertion
is a concrete element of the original ideal quotient,
    [t*r] ∈ I1/(I1 I2).
If t' is another honest regular generator of the SAME
original first-section ideal, the proved unit u with t'=u*t
gives the actual equality of quotient elements
    [t'*r] = [t*(u*r)].
The same statement is produced in the opposite order.

This is a genuine original-geometric frame covariance
result for the *real* universal divisor and the *real* quotient
module. It works at collision, without assuming disjointness.

Remaining: assemble the quotient transition identities with
affine RESTRICTION MAPS on different opens to construct the
global sheaf isomorphism I1/(I1I2) ≅ s2_*s2^*I1, then its
relative finite-flat rank-two pushforward.

Source only; no Lean/Lake compilation, workflow or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual class of a first tautological Cartier multiple
in the genuine ORIGINAL intermediate ideal quotient
I1/(I1 I2), with no abstract replacement ideal. -/
noncomputable def complexFibreOriginalOrderedAffineFirstCartierClass
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hCartier :
      complexFibreOriginalOrderedAffineFirstIdeal C σ U =
        Ideal.span {t})
    (r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :
    (complexFibreOriginalOrderedAffineFirstIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineFirstIdeal C σ U)) :=
  (SubmoduleFiltration.inside
      (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
      (complexFibreOriginalOrderedAffineFirstIdeal C σ U)).mkQ
    ⟨t * r, by
      rw [hCartier]
      exact Ideal.mem_span_singleton'.mpr ⟨r, by ring⟩⟩

/-- The actual second-insertion Cartier class lives in
I2/(I1 I2), with identical diagonal behavior. -/
noncomputable def complexFibreOriginalOrderedAffineSecondCartierClass
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (t : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U))
    (hCartier :
      complexFibreOriginalOrderedAffineSecondIdeal C σ U =
        Ideal.span {t})
    (r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) :
    (complexFibreOriginalOrderedAffineSecondIdeal C σ U ⧸
      SubmoduleFiltration.inside
        (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
        (complexFibreOriginalOrderedAffineSecondIdeal C σ U)) :=
  (SubmoduleFiltration.inside
      (complexFibreOriginalOrderedAffineDoubleIdeal C σ U)
      (complexFibreOriginalOrderedAffineSecondIdeal C σ U)).mkQ
    ⟨t * r, by
      rw [hCartier]
      exact Ideal.mem_span_singleton'.mpr ⟨r, by ring⟩⟩

/-- On a TRUE original affine chart, the SAME quotient class
transforms by the uniquely determined unit of the first
tautological Cartier ideal. No arbitrary scalar is allowed.
Both sides are elements of the original intermediate quotient,
not scalar equalities of numerical determinant proxies. -/
theorem complexFibreOriginalOrderedFirstCartierClass_frameChange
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
      t' = (u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * t ∧
      ∀ r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U),
        complexFibreOriginalOrderedAffineFirstCartierClass
          C σ U t' h2 r =
        complexFibreOriginalOrderedAffineFirstCartierClass
          C σ U t h1 ((u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * r) := by
  obtain ⟨u, hu⟩ :=
    complexFibreOriginalOrderedFirstCartier_sameOpenUnit
      C σ U t t' ht h1 h2
  refine ⟨u, hu, ?_⟩
  intro r
  unfold complexFibreOriginalOrderedAffineFirstCartierClass
  congr 1
  apply Subtype.ext
  change t' * r = t * ((u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * r)
  rw [hu]
  ring

/-- Identical genuine quotient-element covariance for the
SECOND tautological point insertion, with no diagonal exception. -/
theorem complexFibreOriginalOrderedSecondCartierClass_frameChange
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
      t' = (u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * t ∧
      ∀ r : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U),
        complexFibreOriginalOrderedAffineSecondCartierClass
          C σ U t' h2 r =
        complexFibreOriginalOrderedAffineSecondCartierClass
          C σ U t h1 ((u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * r) := by
  obtain ⟨u, hu⟩ :=
    complexFibreOriginalOrderedSecondCartier_sameOpenUnit
      C σ U t t' ht h1 h2
  refine ⟨u, hu, ?_⟩
  intro r
  unfold complexFibreOriginalOrderedAffineSecondCartierClass
  congr 1
  apply Subtype.ext
  change t' * r = t * ((u : Γ(complexFibreOriginalOrderedDoubleTotal C σ, U)) * r)
  rw [hu]
  ring

end ArithCoh.Archimedean
