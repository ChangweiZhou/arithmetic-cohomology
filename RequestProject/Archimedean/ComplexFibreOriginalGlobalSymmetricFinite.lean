import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricChartCartesian
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The SAME original global symmetric q is a FINITE scheme morphism

Let B=X_C×_(Spec ℂ)X_C, with X_C the actual original
complex fibre of the arithmetic curve, and let
  q:B→𝒬_glued
be the original symmetric-invariant morphism from the
actual quotient chart colimit construction.

Assuming the original curve smoothness required by the
earlier finite-type producer, each TRUE local chart
  q_U:B_U=U×_ℂU→Q_U=Spec Γ(B_U)^τ_U
was already constructed and proved finite at source.
Iteration 71 proves the exact CARTESIAN square with
the genuine original open immersions
  j_U:B_U→B,   i_U:Q_U→𝒬_glued.

The pinned IsFinite property is local at the target.
To apply it, one must be careful: the target-chart
restriction q∣_(i_U.opensRange) is not definitionally
the earlier q_U. We construct a true ARROW ISOMORPHISM:
 - the actual original source j_U has EXACTLY the
   open range q⁻¹(i_U.opensRange) (iteration 70);
 - the actual target quotient chart immersion i_U
   identifies Q_U with its own open range;
 - the previous global j_U≫q=q_U≫i_U equation gives
   the exact arrow comparison between those scheme
   restrictions.
Transport local IsFinite q_U through the arrow
isomorphism, then use the original quotient colimit
chart open cover of ALL 𝒬_glued and pinned
IsZariskiLocalAtTarget.of_iSup_eq_top.

This derives a source-level IsFinite of the SAME global
original q, not merely integrality/surjectivity on points.
This is an important independent geometric input for
quotient universal property and Cartier double descent.
It does not by itself prove target separatedness/properness
or universality into NONAFFINE targets, nor branch/collision.

No Lean/Lake/CI or kernel/axiom certification; U source.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The real quotient colimit chart opens cover ALL target
scheme points, not only geometric complex-valued points. -/
theorem complexFibreOriginalSymmetricGluedChart_iSup_opensRange :
    (⨆ U : (complexFibre C σ).affineOpens,
      let iU := complexFibreOriginalSymmetricGluedChart C σ U
      letI : IsOpenImmersion iU :=
        complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
      iU.opensRange) = ⊤ := by
  apply TopologicalSpace.Opens.ext
  intro y
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨U,x,hx⟩ :=
      complexFibreOriginalSymmetricGluedChart_jointly_surjective C σ y
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨U, (Scheme.Hom.mem_opensRange).mpr ⟨x,hx⟩⟩

/-- The ACTUAL restriction of the global q over one
genuine quotient chart open i_U.opensRange is FINITE.
The proof transfers the preexisting finite original q_U
through an isomorphism of ARROWS, not only the equality
of underlying preimage opens. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart_finite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (U : (complexFibre C σ).affineOpens) :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    let iU := complexFibreOriginalSymmetricGluedChart C σ U
    letI : IsOpenImmersion iU :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
    IsFinite (q ∣_ iU.opensRange) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  letI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  let W := iU.opensRange
  have hpre : q ⁻¹ᵁ W = jU.opensRange :=
    complexFibreOriginalGlobalSymmetricQuotient_chart_preimage_opensRange C σ U
  let eX : complexFibreOriginalSymmetricOrderedChart C σ U ≅
      (q ⁻¹ᵁ W).toScheme :=
    IsOpenImmersion.isoOfRangeEq jU (q ⁻¹ᵁ W).ι
      (by
        rw [hpre]
        simp only [Scheme.Opens.range_ι]
        rfl)
  let eY : (complexFibreOriginalSymmetricQuotientDiagram C σ).obj U ≅
      W.toScheme := iU.isoOpensRange
  have heX : eX.hom ≫ (q ⁻¹ᵁ W).ι = jU := by
    exact IsOpenImmersion.isoOfRangeEq_hom_fac jU (q ⁻¹ᵁ W).ι _
  have heY : eY.hom ≫ W.ι = iU :=
    Scheme.Hom.isoOpensRange_hom_ι
  have hcomm : eX.hom ≫ (q ∣_ W) = qU ≫ eY.hom := by
    apply (cancel_mono W.ι).1
    calc
      (eX.hom ≫ (q ∣_ W)) ≫ W.ι =
        eX.hom ≫ ((q ⁻¹ᵁ W).ι ≫ q) := by
          rw [Category.assoc, morphismRestrict_ι]
      _ = (eX.hom ≫ (q ⁻¹ᵁ W).ι) ≫ q := by
          rw [Category.assoc]
      _ = jU ≫ q := by rw [heX]
      _ = qU ≫ iU :=
        complexFibreOriginalGlobalSymmetricQuotient_chart C σ U
      _ = qU ≫ (eY.hom ≫ W.ι) := by rw [heY]
      _ = (qU ≫ eY.hom) ≫ W.ι := by rw [Category.assoc]
  let e : Arrow.mk qU ≅ Arrow.mk (q ∣_ W) :=
    Arrow.isoMk eX eY hcomm
  have hFinite : IsFinite qU :=
    complexFibreOriginalSymmetricPairQuotientChart_isFinite C σ U hSmooth
  exact (MorphismProperty.arrow_mk_iso_iff @IsFinite e).mp hFinite

/-- The SAME ACTUAL global original invariant morphism
q:B=X_C×_ℂX_C→𝒬_glued is FINITE, given the real
original generic-curve smoothness hypothesis already
used by the local finite q_U theorem.

No source-level conclusion of global properness of
the quotient TARGET or scheme categorical quotient
into arbitrary nonaffine targets is drawn here. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalGlobalSymmetricQuotient C σ) := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let W : (complexFibre C σ).affineOpens →
      (complexFibreOriginalSymmetricGluedScheme C σ).Opens :=
    fun U =>
      let iU := complexFibreOriginalSymmetricGluedChart C σ U
      letI : IsOpenImmersion iU :=
        complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
      iU.opensRange
  have hcover : ⨆ U, W U = ⊤ :=
    complexFibreOriginalSymmetricGluedChart_iSup_opensRange C σ
  apply IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := @IsFinite) (f := q) W hcover
  intro U
  exact complexFibreOriginalGlobalSymmetricQuotient_chart_finite C σ hSmooth U

end ArithCoh.Archimedean
