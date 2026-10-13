import RequestProject.Archimedean.ComplexFibreOriginalSymmetricTotalCartesian
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricRelativeTotal
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleDivisor
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Original universal symmetric incidence: genuine scheme-theoretic image

Let B=X_ℂ×_ℂX_ℂ and q:B→Q be the constructed original
finite invariant quotient. Iterations 86/91 constructed
the actual relative total T_Q=X_ℂ×_ℂQ and the CARTESIAN
base change T_B=X_ℂ×_ℂB→T_Q of q.

The original ordered double D₂⊂T_B is a TRUE closed
subscheme cut out by the PRODUCT of the two tautological
Cartier ideals, including the nonreduced diagonal.
Its composite with T_B→T_Q is a genuine FINITE scheme map
  h:D₂→T_Q.

The correct first candidate for a descended universal
incidence locus is the SCHEME-THEORETIC IMAGE of h,
not its reduced point-set image and not D₂ itself
(which has generic rank four over Q).

Mathlib's actual `Scheme.Hom.image` construction
gives Z=(ker h).subscheme with a genuine CLOSED
IMMERSION Z↪T_Q and a canonical factor D₂→Z.
This source proves that factorization and, because
h is finite and hence closed, identifies the support
of Z with the TRUE image of h (not just its closure).
The map D₂→Z is consequently surjective on all
scheme points, including nonclosed points.

Critical boundary: Z is a canonical *closed* subscheme,
but being the desired effective Cartier divisor finite
flat of rank two still needs the local invariants,
nilpotent collision and module-rank comparison. Nothing
here assumes flatness or infers rank two from a generic
point count. Source candidate U; no Lean/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual ORIGINAL doubled incidence morphism is finite,
as it is the composite of a true closed immersion and the
base change of the original finite symmetric quotient q. -/
theorem complexFibreOriginalDoubleToSymmetricIncidence_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalDoubleToSymmetricIncidence C σ) := by
  let j := complexFibreOriginalOrderedDoubleImmersion C σ
  let t := complexFibreOriginalOrderedTotalToSymmetricTotal C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  letI : IsFinite j := inferInstance
  letI : IsFinite t :=
    complexFibreOriginalOrderedTotalToSymmetricTotal_isFinite C σ hSmooth
  change IsFinite (j ≫ t)
  infer_instance

/-- The genuine schematic image is (ker h).subscheme
for the SAME actual D₂→X_ℂ×Q map. Its defining
ideal sheaf is not replaced by radical or support. -/
noncomputable abbrev complexFibreOriginalSymmetricIncidenceImage : Scheme :=
  (complexFibreOriginalDoubleToSymmetricIncidence C σ).image

/-- Original closed immersion of the SCHEMATIC incidence
image into the actual original curve over Q. -/
noncomputable def complexFibreOriginalSymmetricIncidenceImageImmersion :
    complexFibreOriginalSymmetricIncidenceImage C σ ⟶
      complexFibreOriginalSymmetricRelativeTotal C σ :=
  (complexFibreOriginalDoubleToSymmetricIncidence C σ).imageι

theorem complexFibreOriginalSymmetricIncidenceImageImmersion_isClosed :
    IsClosedImmersion
      (complexFibreOriginalSymmetricIncidenceImageImmersion C σ) := by
  dsimp [complexFibreOriginalSymmetricIncidenceImageImmersion,
    complexFibreOriginalSymmetricIncidenceImage]
  infer_instance

/-- Canonical map of the ACTUAL ordered double D₂ to its
scheme-theoretic image over Q. No quotient or rank
assumption enters its definition. -/
noncomputable def complexFibreOriginalDoubleToSymmetricIncidenceImage :
    complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricIncidenceImage C σ :=
  (complexFibreOriginalDoubleToSymmetricIncidence C σ).toImage

/-- EXACT factorization of the true original
incidence morphism through its genuine closed schematic image. -/
theorem complexFibreOriginalDoubleToSymmetricIncidenceImage_fac :
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ ≫
      complexFibreOriginalSymmetricIncidenceImageImmersion C σ =
    complexFibreOriginalDoubleToSymmetricIncidence C σ :=
  (complexFibreOriginalDoubleToSymmetricIncidence C σ).toImage_imageι

/-- Because the original h:D₂→X_ℂ×Q is FINITE, its
set-theoretic image is already closed. Consequently
the genuine schematic image has EXACTLY that support,
on ALL original scheme points including nonclosed points. -/
theorem complexFibreOriginalSymmetricIncidenceImage_range
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Set.range (complexFibreOriginalSymmetricIncidenceImageImmersion C σ) =
      Set.range (complexFibreOriginalDoubleToSymmetricIncidence C σ) := by
  let h := complexFibreOriginalDoubleToSymmetricIncidence C σ
  letI : IsFinite h :=
    complexFibreOriginalDoubleToSymmetricIncidence_isFinite C σ hSmooth
  letI : IsProper h := inferInstance
  letI : UniversallyClosed h := inferInstance
  have hc : IsClosed (Set.range h) := by
    simpa only [Set.image_univ] using h.isClosedMap isClosed_univ
  change Set.range h.imageι = Set.range h
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
  exact hc.closure_eq

/-- The genuine original ordered double surjects on
SCHEME POINTS onto its actual schematic incidence image,
not merely onto an ad hoc subset of complex closed points.
This does not identify local rings of the two schemes. -/
theorem complexFibreOriginalDoubleToSymmetricIncidenceImage_surjective
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    Function.Surjective
      (complexFibreOriginalDoubleToSymmetricIncidenceImage C σ) := by
  let h := complexFibreOriginalDoubleToSymmetricIncidence C σ
  let j := complexFibreOriginalSymmetricIncidenceImageImmersion C σ
  let d := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalSymmetricIncidenceImageImmersion_isClosed C σ
  have hrange :
      Set.range j = Set.range h :=
    complexFibreOriginalSymmetricIncidenceImage_range C σ hSmooth
  intro z
  have hz : j z ∈ Set.range h := by
    rw [← hrange]
    exact ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, ?_⟩
  apply j.isClosedEmbedding.injective
  have hfac := complexFibreOriginalDoubleToSymmetricIncidenceImage_fac C σ
  have hpoint := congrArg
    (fun m : complexFibreOriginalOrderedDoubleScheme C σ ⟶
      complexFibreOriginalSymmetricRelativeTotal C σ => m w) hfac
  calc
    j (d w) = h w := by
      simpa only [Scheme.Hom.comp_apply] using hpoint
    _ = j z := hw

end ArithCoh.Archimedean
