import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFinite
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Original nonaffine target: the TRUE quotient restricted over target affines

Let q:B=X_ℂ×_ℂX_ℂ→Q be the ACTUAL original finite,
surjective and involution-invariant global symmetric
quotient map. Let f:B→Y be any swap-invariant SCHEME
morphism to an arbitrary NONAFFINE scheme Y, and let
V be one genuine affine open of Y.

The earlier original orbit-fibre theorem shows the source
open O=f⁻¹(V) is saturated, hence is q⁻¹(W) for a TRUE
quotient open W⊆Q. Topological descent alone is not a
morphism of schemes, so we construct its REAL restricted
scheme map q_W:O.toScheme→W.toScheme using the genuine
open-immersion lifting universal property.

The resulting square with the SAME original q is
SCHEME-THEORETIC CARTESIAN, not merely set-theoretic.
It follows that q_W is finite by genuine base change,
surjective from the existing original q-surjectivity,
and a topological quotient via finite/proper closedness.

The point of this step is to isolate the EXACT local
ringed-space map to which the fixed principal-ring
localization theorems of iterations 82–88 must attach.
It is not yet a categorical quotient on W: the
original q_W structure-sheaf invariant equalizer and
local affine-target morphism factorization remain M.

No auxiliary quotient scheme, abstract open or finite
property is an assumption. Source U; no Lean/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- For EVERY genuine affine open V of an ARBITRARY target scheme Y
and EVERY original swap-invariant map f:B→Y, the original
finite quotient q has a true cartesian restriction q_W over
the uniquely saturated quotient-open locus W. Its finiteness,
surjectivity and topological quotient property are all DERIVED.

This is a SCHEME restriction statement, including all
nonclosed points and the original local rings, and not
the still-missing sheaf-equalizer assertion. -/
theorem complexFibreOriginalNonaffineTargetAffine_restrictedQuotient
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
    (V : Y.affineOpens) :
    ∃ (W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens)
      (hW : (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
        f ⁻¹ᵁ V.1),
      let q := complexFibreOriginalGlobalSymmetricQuotient C σ
      let O := f ⁻¹ᵁ V.1
      let qW := originalSchemePullbackOpenMap q W O hW
      IsPullback qW O.ι W.ι q ∧
      IsFinite qW ∧ Function.Surjective qW ∧ IsQuotientMap qW := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let O := f ⁻¹ᵁ V.1
  obtain ⟨W, hW⟩ :=
    complexFibreOriginalGlobalSymmetricQuotient_targetOpen_descends
      C σ hSmooth f hf V.1
  let qW := originalSchemePullbackOpenMap q W O hW
  have hPB : IsPullback qW O.ι W.ι q :=
    originalSchemePullbackOpenMap_isPullback q W O hW
  have hFin : IsFinite qW := by
    letI : IsFinite q :=
      complexFibreOriginalGlobalSymmetricQuotient_isFinite
        C σ hSmooth
    exact MorphismProperty.of_isPullback hPB inferInstance
  have hSurj : Function.Surjective qW := by
    intro w
    obtain ⟨x, hx⟩ :=
      (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ)
        (W.ι w)
    have hxW : x ∈ q ⁻¹ᵁ W := by
      change q x ∈ W
      rw [hx]
      exact w.property
    have hxO : x ∈ O := by
      simpa only [hW] using hxW
    let xO : O.toScheme := ⟨x, hxO⟩
    refine ⟨xO, ?_⟩
    letI : IsOpenImmersion W.ι := inferInstance
    apply W.ι.isOpenEmbedding.injective
    have hEq := congrArg
      (fun m : O.toScheme ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
        m xO)
      (originalSchemePullbackOpenMap_fac q W O hW)
    calc
      W.ι (qW xO) = q x := by
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using hEq
      _ = W.ι w := hx
  have hQuot : IsQuotientMap qW := by
    letI : IsFinite qW := hFin
    letI : IsProper qW := inferInstance
    letI : UniversallyClosed qW := inferInstance
    exact qW.isClosedMap.isQuotientMap qW.continuous hSurj
  exact ⟨W, hW, hPB, hFin, hSurj, hQuot⟩

end ArithCoh.Archimedean
