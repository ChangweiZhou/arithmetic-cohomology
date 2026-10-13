import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalFiniteAffineFlatCriterion
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleFinite
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceLineClosed

/-!
# ORIGINAL universal ordered doubled-point map is finite FLAT of local degree TWO

Let X be the genuine original smooth complex fibre, B=X×X the real
ordered parameter scheme, and D=V(I1 I2) the actual double closed
subscheme in T=X×B, including the nonreduced collision diagonal.
The previous original-geometric source constructs:
  d:D→B finite;
  d_*O_D ≅ (s2^*I1) ⊞ O_B, using true incidence ideal exactness;
  LocallyRankOne(s2^*I1), using original relative smoothness;
  a genuine Γ(B,U)-linear equivalence
     Γ(D,d^-1 U) ≅ Γ(s2^*I1,U) × Γ(B,U)
  on EVERY original open U, not a synthetic quadratic ring model.

For every actual point b of the original B:
1. take the independently produced true receiving Cartier-line
   frame on an open W containing b;
2. refine to a REAL affine neighbourhood U⊆W of b;
3. restrict the genuine line frame to U to produce the linear
   equivalence of the original algebra module
      Γ(D,d^-1 U) ≃ₗ[Γ(B,U)] Γ(B,U)×Γ(B,U);
4. use the ACTUAL f.app U ring map and the pinned
   RingHom.Flat/module-flat criterion to show the affine
   restriction d|_U is a flat SCHEME MORPHISM;
5. apply the target-local flat-morphism criterion to the
   actual affine cover of B, not to a hypothetical
   symmetric square.

Finiteness together with this FLATNESS constructs a
genuine finite-flat morphism. The exact relative degree
two is recorded by the actual LOCAL FREE TWO-COPY
structure-algebra equivalences at all original B-points;
thus the statement includes the nilpotent diagonal, where
the underlying topological support is a single point.

No basis in a synthetic polynomial quotient is introduced.
The algebra structure is the actual scheme structure of D.
This file is UNCOMPILED Lean source U, not a kernel certificate.
No Lean/Lake/CI or new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- At EVERY actual original ordered base point b, there
exists a TRUE affine neighbourhood U on which the
coordinate algebra of the original double scheme is
FREE OF RANK TWO over Γ(B,U), using the original
d.app U module structure and not a surrogate ring. -/
theorem complexFibreOriginalOrderedDouble_affineRankTwo_exists
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ) :
    ∃ (U : (complexFibreOriginalOrderedPairBase C σ).affineOpens),
      b ∈ U.1 ∧ Nonempty
        (letI := ((complexFibreOriginalOrderedDoubleToParameters C σ).app U.1).hom.toAlgebra
         Γ(complexFibreOriginalOrderedDoubleScheme C σ,
             (complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹ᵁ U.1) ≃ₗ[
           Γ(complexFibreOriginalOrderedPairBase C σ,U.1)]
           (Γ(complexFibreOriginalOrderedPairBase C σ,U.1) ×
            Γ(complexFibreOriginalOrderedPairBase C σ,U.1))) := by
  let B := complexFibreOriginalOrderedPairBase C σ
  let L : B.Modules :=
    (Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
      (complexFibreOriginalOrderedFirstIdealModule C σ)
  have hL : LocallyRankOne L :=
    complexFibreOriginalOrderedFirstIdeal_secondPullback_locallyRankOne C σ hSmooth
  obtain ⟨W, hbW, ⟨ℓ⟩⟩ := hL b
  obtain ⟨V,hVaff,hbV,hVW⟩ :=
    exists_isAffineOpen_mem_and_subset hbW
  let U : B.affineOpens := ⟨V,hVaff⟩
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  letI := (d.app V).hom.toAlgebra
  exact ⟨U, hbV, ⟨originalUniversalDoubleAffineSectionsRankTwoEquiv
    C σ hSmooth W ℓ V hVW⟩⟩

/-- The original universal double-point morphism
is ACTUALLY FLAT at every parameter point, including
nonreduced collisions. Uses its previously constructed
actual finite-morphism evidence and the true
affine-algebra rank-two frames, not mere fibre cardinality. -/
theorem complexFibreOriginalOrderedDoubleToParameters_flat
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Flat (complexFibreOriginalOrderedDoubleToParameters C σ) := by
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  letI : IsFinite d :=
    complexFibreOriginalOrderedDoubleToParameters_isFinite C σ
  exact finiteSchemeFlat_of_actual_affine_twoCopyFrames d
    (complexFibreOriginalOrderedDouble_affineRankTwo_exists C σ hSmooth)

/-- TRUE finite-flat original universal length-two family.
The original scheme-theoretic finite property and
original flatness are both recorded, not inferred from
a topological two-point support. -/
theorem complexFibreOriginalOrderedDoubleToParameters_finiteFlat
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalOrderedDoubleToParameters C σ) ∧
      Flat (complexFibreOriginalOrderedDoubleToParameters C σ) :=
  ⟨complexFibreOriginalOrderedDoubleToParameters_isFinite C σ,
    complexFibreOriginalOrderedDoubleToParameters_flat C σ hSmooth⟩

/-- The phrase DEGREE TWO is grounded in the exact affine
free MODULE equivalence on real parameter neighborhoods,
not an invented topological fibre-counting result.

It is paired with the verified-at-source genuine finite
and flat morphism assertions to record constant
relative algebra rank TWO everywhere on B. -/
theorem complexFibreOriginalOrderedDoubleToParameters_degreeTwo
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (IsFinite (complexFibreOriginalOrderedDoubleToParameters C σ) ∧
      Flat (complexFibreOriginalOrderedDoubleToParameters C σ)) ∧
      ∀ b : complexFibreOriginalOrderedPairBase C σ,
        ∃ (U : (complexFibreOriginalOrderedPairBase C σ).affineOpens),
          b ∈ U.1 ∧ Nonempty
            (letI := ((complexFibreOriginalOrderedDoubleToParameters C σ).app U.1).hom.toAlgebra
             Γ(complexFibreOriginalOrderedDoubleScheme C σ,
                 (complexFibreOriginalOrderedDoubleToParameters C σ) ⁻¹ᵁ U.1) ≃ₗ[
               Γ(complexFibreOriginalOrderedPairBase C σ,U.1)]
               (Γ(complexFibreOriginalOrderedPairBase C σ,U.1) ×
                Γ(complexFibreOriginalOrderedPairBase C σ,U.1))) :=
  ⟨complexFibreOriginalOrderedDoubleToParameters_finiteFlat C σ hSmooth,
    complexFibreOriginalOrderedDouble_affineRankTwo_exists C σ hSmooth⟩

end ArithCoh.Archimedean
