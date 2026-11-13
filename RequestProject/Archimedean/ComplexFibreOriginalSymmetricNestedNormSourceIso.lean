import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormSquares
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Original restricted nested source chart is an isomorphism under exact containment

For the REAL original product schemes B_U ⊂ B_V of the complex
arithmetic curve, the preceding source constructed the actual
restricted norm-principal scheme map

  r_n : D_BU(r* n) → D_BV(n),

and proved r_n is an open immersion. A genuine inverse is needed
before passing from the original ordered source to its invariant
quotient; its existence is NOT automatic from open immersion.

This module isolates the precise condition:
  D_BV(n) ≤ opensRange(r_UV).

It constructs, using original point image and the literal preimage
open equality, a proof that r_n is SURJECTIVE on ALL scheme points.
The existing open immersion + surjectivity then gives an ACTUAL
isomorphism of schemes (including their nonreduced structure),
via the pinned Mathlib
\`isIso_of_isOpenImmersion_of_opensRange_eq_top\`.

This is the first missing leaf S2b-D2 from iteration 38.
It does not infer that the target quotient transition t_n is an
isomorphism; the correct next step is equivariant transport of
the induced original sheaf ring isomorphism and of fixed rings.

No Lean/Lake/CI or axiom certification; source candidate U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- For an ACTUAL open immersion f:X→Y and a REAL target open W
contained in f's image, the restricted scheme map from
f⁻¹W.toScheme to W.toScheme is an isomorphism.

The result uses the *same actual open map* constructed in the
original cartesian quotient-principal-open module rather than
replacing f by an unrelated affine model. -/
theorem originalSchemePullbackOpenMap_isIso_of_image
    {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (W : Y.Opens) (V : X.Opens) (hV : f ⁻¹ᵁ W = V)
    (hW : W ≤ f.opensRange) :
    IsIso (originalSchemePullbackOpenMap f W V hV) := by
  let g := originalSchemePullbackOpenMap f W V hV
  haveI : IsOpenImmersion g := by
    have hg : IsOpenImmersion (g ≫ W.ι) := by
      rw [originalSchemePullbackOpenMap_fac]
      infer_instance
    exact IsOpenImmersion.of_comp g W.ι
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top g
  apply TopologicalSpace.Opens.ext
  intro y
  constructor
  · intro _
    trivial
  · intro _
    have hy : W.ι y ∈ f.opensRange := hW y.property
    obtain ⟨x, hx⟩ := (Scheme.Hom.mem_opensRange).mp hy
    have hxV : x ∈ V := by
      have hxW : x ∈ f ⁻¹ᵁ W := by
        change f x ∈ W
        rw [hx]
        exact y.property
      rw [hV] at hxW
      exact hxW
    let xV : V.toScheme := ⟨x, hxV⟩
    have hfac := originalSchemePullbackOpenMap_fac f W V hV
    have hpoint := congrArg
      (fun h : V.toScheme ⟶ Y => h xV) hfac
    have hgoal : g xV = y := by
      apply W.ι.isOpenEmbedding.injective
      calc
        W.ι (g xV) = f (V.ι xV) := by
          simpa only [Scheme.Hom.comp_apply] using hpoint
        _ = W.ι y := hx
    exact (Scheme.Hom.mem_opensRange).mpr ⟨xV, hgoal⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)
  (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)

/-- For the SAME actual original nested affine product chart
r_UV:B_U→B_V, an invariant principal target open D(n_V)
contained in the literal original source image yields a genuine
SCHEME ISOMORPHISM between its original norm-open restrictions.

The hypothesis is the precise image condition, not an invented
"cover descent" field or a condition only on complex points. -/
theorem complexFibreOriginalSymmetricNestedNormSourceMap_isIso
    (hContained :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange) :
    IsIso (complexFibreOriginalSymmetricNestedNormSourceMap
      C σ hUV v) := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  exact originalSchemePullbackOpenMap_isIso_of_image r
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricRestrictedNormOpen_preimage C σ hUV v)
    hContained

end ArithCoh.Archimedean
