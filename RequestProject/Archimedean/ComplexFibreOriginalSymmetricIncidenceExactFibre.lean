import RequestProject.Archimedean.ComplexFibreOriginalSymmetricIncidenceFinite
import RequestProject.Archimedean.ComplexFibreOriginalOrderedDoubleToSymmetric

/-!
# Exact geometric fibres of the ORIGINAL schematic symmetric incidence

The original ordered universal double D₂→B has two actual tautological
sections. The finite geometric incidence Z→Q was constructed
schematically as the image of D₂→X_ℂ×Q. The earlier orbit-fibre
argument showed only that every genuine fibre of Z→Q is CONTAINED
in the images of those two sections.

The missing converse is not a trivial count: we verify that both
actual ordered incidence sections still project to the SAME
original symmetric parameter under the schematic-image map,
using the exact ORIGINAL scheme-morphism equations from iterations
80 and 100. This gives literal equality
   (Z→Q)^{-1}({q(b)}) = {e(s₁(b)),e(s₂(b))}
for ALL scheme points b of B, including points on the
nonreduced collision diagonal.

Thus the finite incidence morphism Z→Q is additionally
SURJECTIVE, proved from genuine q:B→Q surjectivity rather
than hypothesized flatness or fibre rank.

WARNING: this is an equality of underlying SCHEME POINTS,
not a claim of length two, finite-flatness, or Cartier
invertibility of the schematic incidence. A doubled
nonreduced point may have underlying point-set cardinal 1.
The remaining key mathematical producer is precisely its
STRUCTURE-SHEAF quotient/multiplicity at the diagonal.

Uncompiled Lean source U; no kernel/CI acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL first tautological incidence section maps into
the original schematic symmetric incidence Z, and its original
parameter equals the same genuine global symmetric quotient q. -/
theorem complexFibreOriginalSymmetricIncidence_first_parameter
    (b : complexFibreOriginalOrderedPairBase C σ) :
    complexFibreOriginalSymmetricIncidenceImageToParameters C σ
      (complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
        (complexFibreOriginalOrderedDoubleFirstSection C σ b)) =
    complexFibreOriginalGlobalSymmetricQuotient C σ b := by
  have he := congrArg
    (fun m : complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ =>
      m (complexFibreOriginalOrderedDoubleFirstSection C σ b))
    (complexFibreOriginalDoubleIncidenceImage_parameter_fac C σ)
  have hs := congrArg
    (fun m : complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ => m b)
    (complexFibreOriginalOrderedDoubleFirst_toSymmetric C σ)
  calc
    complexFibreOriginalSymmetricIncidenceImageToParameters C σ
        (complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
          (complexFibreOriginalOrderedDoubleFirstSection C σ b)) =
      complexFibreOriginalOrderedDoubleToSymmetric C σ
        (complexFibreOriginalOrderedDoubleFirstSection C σ b) := by
        simpa only [Scheme.Hom.comp_apply] using he
    _ = complexFibreOriginalGlobalSymmetricQuotient C σ b := by
      simpa only [Scheme.Hom.comp_apply] using hs

/-- The ORIGINAL second tautological incidence section has
the same exact symmetric quotient parameter, even when
the two original ordered points coincide. -/
theorem complexFibreOriginalSymmetricIncidence_second_parameter
    (b : complexFibreOriginalOrderedPairBase C σ) :
    complexFibreOriginalSymmetricIncidenceImageToParameters C σ
      (complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
        (complexFibreOriginalOrderedDoubleSecondSection C σ b)) =
    complexFibreOriginalGlobalSymmetricQuotient C σ b := by
  have he := congrArg
    (fun m : complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ =>
      m (complexFibreOriginalOrderedDoubleSecondSection C σ b))
    (complexFibreOriginalDoubleIncidenceImage_parameter_fac C σ)
  have hs := congrArg
    (fun m : complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ => m b)
    (complexFibreOriginalOrderedDoubleSecond_toSymmetric C σ)
  calc
    complexFibreOriginalSymmetricIncidenceImageToParameters C σ
        (complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
          (complexFibreOriginalOrderedDoubleSecondSection C σ b)) =
      complexFibreOriginalOrderedDoubleToSymmetric C σ
        (complexFibreOriginalOrderedDoubleSecondSection C σ b) := by
        simpa only [Scheme.Hom.comp_apply] using he
    _ = complexFibreOriginalGlobalSymmetricQuotient C σ b := by
      simpa only [Scheme.Hom.comp_apply] using hs

/-- EXACT underlying geometric fibre of the genuine
schematic image Z over every q(b), with no neglected
original points and no reduction to complex closed points.
Scheme structures are retained on Z even though the
displayed equation is an equality of point-sets. -/
theorem complexFibreOriginalSymmetricIncidenceImage_fibre_eq_two
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ) :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    let e := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
    let s₁ := complexFibreOriginalOrderedDoubleFirstSection C σ
    let s₂ := complexFibreOriginalOrderedDoubleSecondSection C σ
    ((complexFibreOriginalSymmetricIncidenceImageToParameters C σ) ⁻¹'
      {q b}) = {e (s₁ b), e (s₂ b)} := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let e := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
  let s₁ := complexFibreOriginalOrderedDoubleFirstSection C σ
  let s₂ := complexFibreOriginalOrderedDoubleSecondSection C σ
  apply Set.Subset.antisymm
  · exact complexFibreOriginalSymmetricIncidenceImage_fibre_subset_two
      C σ hSmooth b
  · intro z hz
    change z = e (s₁ b) ∨ z = e (s₂ b) at hz
    rcases hz with rfl | rfl
    · change complexFibreOriginalSymmetricIncidenceImageToParameters C σ
        (e (s₁ b)) = q b
      exact complexFibreOriginalSymmetricIncidence_first_parameter C σ b
    · change complexFibreOriginalSymmetricIncidenceImageToParameters C σ
        (e (s₂ b)) = q b
      exact complexFibreOriginalSymmetricIncidence_second_parameter C σ b

/-- The ACTUAL finite schematic incidence map Z→Q is surjective
on ALL scheme points, from the true original q surjectivity
and the first tautological incidence section. No flatness or
Cartier property is inferred. -/
theorem complexFibreOriginalSymmetricIncidenceImageToParameters_surjective :
    Function.Surjective
      (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) := by
  intro y
  obtain ⟨b,hb⟩ :=
    (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ) y
  refine ⟨complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
      (complexFibreOriginalOrderedDoubleFirstSection C σ b),?_⟩
  exact (complexFibreOriginalSymmetricIncidence_first_parameter
    C σ b).trans hb

/-- Finite AND surjective is the precise original-geometric
property now established. Its relative algebra rank is
not inferred from fibre cardinality. -/
theorem complexFibreOriginalSymmetricIncidenceImageToParameters_finite_surjective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) ∧
      Function.Surjective
        (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) :=
  ⟨complexFibreOriginalSymmetricIncidenceImageToParameters_isFinite
      C σ hSmooth,
    complexFibreOriginalSymmetricIncidenceImageToParameters_surjective C σ⟩

end ArithCoh.Archimedean
