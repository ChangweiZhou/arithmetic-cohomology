import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedImageSaturation
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairAffineOverlap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The intersection of TWO original symmetric quotient chart images is exact

Let U,V⊆W be genuine affine opens of the ACTUAL original
complex curve. The original product schemes B_U,B_V,B_W
have real open immersions r_UW,r_VW into B_W. The corresponding
invariant quotient schemes Q_U,Q_V,Q_W have genuine open
immersions t_UW,t_VW into Q_W (iteration 51).

Put T=U∩V, affine by original curve separatedness.
The original ordered-pair open loci satisfy
  W_T = W_U ∩ W_V
by their two TRUE projections. Consequently the images of
B_U and B_V in the actual B_W have EXACT scheme-open
intersection equal to the image of B_T in B_W.

The nontrivial quotient step is that the ACTUAL quotient
q_W:B_W→Q_W saturates each of these source-image opens:
iteration 54 proves q_W^-1(image(t_AW))=image(r_AW)
for each A⊆W. Surjectivity of q_W on ALL underlying
scheme points (the genuine integral extension of fixed
rings) then detects equality of target opens:
  image(t_TW) = image(t_UW) ∩ image(t_VW)
as a literal equality of the original quotient Zariski
opens in Q_W. No geometric closed-point reduction, no
hypothetical quotient-fibre orbit lemma, no global Sym²
target is assumed.

This is the exact common-target image-intersection producer
for locally directed gluing. The remaining step is to build
the original affine-open indexed quotient diagram, prove the
Mathlib IsLocallyDirected diagram condition, then form its
scheme colimit. A global quotient or universal double divisor
is NOT constructed in this module.

Uncompiled source U; no Lean/Lake/CI/kernel proof claim.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- A formulation of iteration-54 saturation using EXACTLY the
open images of the actual original quotient/source transitions,
not the auxiliary iSup notation for the quotient image. -/
theorem complexFibreOriginalSymmetricNestedImage_saturationRange
    {U V : (complexFibre C σ).affineOpens} (hUV : U.1 ≤ V.1) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI : IsOpenImmersion
      (complexFibreOriginalSymmetricQuotientTransition C σ hUV) :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hUV
    letI : IsOpenImmersion
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
    (complexFibreOriginalSymmetricPairQuotientChart C σ V) ⁻¹ᵁ
      (complexFibreOriginalSymmetricQuotientTransition C σ hUV).opensRange =
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  letI : IsOpenImmersion t :=
    complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hUV
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  have hImage : t.opensRange =
      complexFibreOriginalSymmetricNestedQuotientImageOpen C σ hUV := by
    apply TopologicalSpace.Opens.ext
    intro y
    change y ∈ Set.range t ↔
      y ∈ complexFibreOriginalSymmetricNestedQuotientImageOpen C σ hUV
    exact (Set.ext_iff.mp
      (complexFibreOriginalSymmetricQuotientTransition_range_eq_open
        C σ hUV) y)
  rw [hImage]
  exact complexFibreOriginalSymmetricNestedImage_saturation C σ hUV

/-- TRUE SOURCE image intersection in the ACTUAL B_W scheme:
for U,V⊆W, the original product chart B_T of T=U∩V
has precisely the common image of B_U and B_V.

This is a scheme OPEN equality proved from the original
two-projection pair-locus identity, not from a surjectivity
assumption on product points. -/
theorem complexFibreOriginalSymmetricNestedSourceImages_inf
    (U V W : (complexFibre C σ).affineOpens)
    (hUW : U.1 ≤ W.1) (hVW : V.1 ≤ W.1) :
    let T := complexFibreOriginalAffineOpen_inf C σ U V
    let hTW : T.1 ≤ W.1 := (inf_le_left : T.1 ≤ U.1).trans hUW
    let rT := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTW
    let rU := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUW
    let rV := complexFibreOriginalSymmetricOrderedChartRestrict C σ hVW
    letI : IsOpenImmersion rT :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hTW
    letI : IsOpenImmersion rU :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUW
    letI : IsOpenImmersion rV :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hVW
    rT.opensRange = rU.opensRange ⊓ rV.opensRange := by
  let T := complexFibreOriginalAffineOpen_inf C σ U V
  let hTW : T.1 ≤ W.1 := (inf_le_left : T.1 ≤ U.1).trans hUW
  let rT := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTW
  let rU := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUW
  let rV := complexFibreOriginalSymmetricOrderedChartRestrict C σ hVW
  letI : IsOpenImmersion rT :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hTW
  letI : IsOpenImmersion rU :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUW
  letI : IsOpenImmersion rV :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hVW
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ W
  have ht := complexFibreOriginalSymmetricOrderedChartRestrict_range_eq
    C σ hTW
  have hu := complexFibreOriginalSymmetricOrderedChartRestrict_range_eq
    C σ hUW
  have hv := complexFibreOriginalSymmetricOrderedChartRestrict_range_eq
    C σ hVW
  apply TopologicalSpace.Opens.ext
  intro x
  change x ∈ Set.range rT ↔
    (x ∈ Set.range rU ∧ x ∈ Set.range rV)
  rw [ht, hu, hv]
  change (j x ∈ complexFibreOriginalSymmetricPairOpen C σ T) ↔
    (j x ∈ complexFibreOriginalSymmetricPairOpen C σ U ∧
     j x ∈ complexFibreOriginalSymmetricPairOpen C σ V)
  rw [complexFibreOriginalSymmetricPairOpen_inf C σ U V]
  rfl

/-- ACTUAL ORIGINAL QUOTIENT TARGET image intersection:
for any genuine original affine U,V contained in W,
the image of Q_(U∩V) in Q_W is exactly the intersection
of the two open quotient chart images.

The proof uses the literal q_W-saturation equality and
the FULL surjectivity of the actual original q_W, and
is an equality of true scheme Zariski opens. -/
theorem complexFibreOriginalSymmetricNestedQuotientImages_inf
    (U V W : (complexFibre C σ).affineOpens)
    (hUW : U.1 ≤ W.1) (hVW : V.1 ≤ W.1) :
    let T := complexFibreOriginalAffineOpen_inf C σ U V
    let hTW : T.1 ≤ W.1 := (inf_le_left : T.1 ≤ U.1).trans hUW
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    let tT := complexFibreOriginalSymmetricQuotientTransition C σ hTW
    let tU := complexFibreOriginalSymmetricQuotientTransition C σ hUW
    let tV := complexFibreOriginalSymmetricQuotientTransition C σ hVW
    letI : IsOpenImmersion tT :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hTW
    letI : IsOpenImmersion tU :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hUW
    letI : IsOpenImmersion tV :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hVW
    tT.opensRange = tU.opensRange ⊓ tV.opensRange := by
  let T := complexFibreOriginalAffineOpen_inf C σ U V
  let hTW : T.1 ≤ W.1 := (inf_le_left : T.1 ≤ U.1).trans hUW
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  let qW := complexFibreOriginalSymmetricPairQuotientChart C σ W
  let tT := complexFibreOriginalSymmetricQuotientTransition C σ hTW
  let tU := complexFibreOriginalSymmetricQuotientTransition C σ hUW
  let tV := complexFibreOriginalSymmetricQuotientTransition C σ hVW
  letI : IsOpenImmersion tT :=
    complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hTW
  letI : IsOpenImmersion tU :=
    complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hUW
  letI : IsOpenImmersion tV :=
    complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hVW
  have hSatT := complexFibreOriginalSymmetricNestedImage_saturationRange C σ hTW
  have hSatU := complexFibreOriginalSymmetricNestedImage_saturationRange C σ hUW
  have hSatV := complexFibreOriginalSymmetricNestedImage_saturationRange C σ hVW
  have hSource :=
    complexFibreOriginalSymmetricNestedSourceImages_inf
      C σ U V W hUW hVW
  apply TopologicalSpace.Opens.ext
  intro y
  obtain ⟨x, rfl⟩ :=
    (complexFibreOriginalSymmetricPairQuotientChart_surjective C σ W) y
  change
    (x ∈ qW ⁻¹ᵁ tT.opensRange) ↔
      (x ∈ qW ⁻¹ᵁ tU.opensRange ∧
        x ∈ qW ⁻¹ᵁ tV.opensRange)
  rw [hSatT, hSatU, hSatV, hSource]
  rfl

end ArithCoh.Archimedean
