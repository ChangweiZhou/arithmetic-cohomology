import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricQuotient
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGluedScheme
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientTransition
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Exact nonaffine target GLUING from original quotient-chart factors

The original ordered pair B=X_ℂ×X_ℂ, actual affine product charts B_U,
actual invariant quotients Q_U=Spec Γ(B_U)^swap, nested open transitions
t_UV:Q_U→Q_V, and original global glued q:B→Q have already been
constructed in the Faltings source.

The previously proved affine-target quotient universal property
only handles Y=Spec R. The true remaining nonaffine quotient step
requires LOCAL SCHEME factorization into a general target scheme Y.

This file proves the LAST categorical gluing step backward, with
only the EXACT missing local producers explicitly parameterized:
  (i) for each real quotient chart Q_U, an actual morphism
      g_U:Q_U→Y with q_U≫g_U=j_U≫f;
  (ii) left cancellation by the original local q_U on maps
      Q_U→Y, for this same target Y.

No target-chart transition cocycle is assumed. It is DERIVED from
the original q_U/r_UV/q_V/t_UV scheme square and cancellation.
The resulting maps form a genuine cocone of the existing ORIGINAL
scheme quotient diagram and therefore induce the same global
colimit scheme morphism g:Q→Y.

We then prove the actual scheme factor identity q≫g=f and
global uniqueness using the actual original B_U→B open cover.
Thus the only unsolved nonaffine quotient step is the precise
local-on-quotient sheaf/target-affine descent and cancellation
producers, NOT any additional global cocycle axiom.

This is a conditional mathematical consumer, not a claim the
local producers exist for all nonaffine Y; this module does not
use a fake global quotient or a supplied final coequalizer.

Source U: no Lean/Lake/CI/kernel/axiom certification.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {Y : Scheme}
  (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
  (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
  (g : ∀ U : (complexFibre C σ).affineOpens,
    (complexFibreOriginalSymmetricQuotientDiagram C σ).obj U ⟶ Y)
  (hfac : ∀ U : (complexFibre C σ).affineOpens,
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ g U =
      complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫ f)
  (hcancel : ∀ (U : (complexFibre C σ).affineOpens)
      (a b : (complexFibreOriginalSymmetricQuotientDiagram C σ).obj U ⟶ Y),
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ a =
      complexFibreOriginalSymmetricPairQuotientChart C σ U ≫ b →
    a = b)

/-- The original nested quotient factor compatibility is DERIVED,
rather than supplied as a fictitious target transition relation.
This applies to ANY target scheme Y whenever its genuine original
local factorization and cancellation are proved. -/
theorem complexFibreOriginalSymmetricNonaffineChartFactor_natural
    {U V : (complexFibre C σ).affineOpens} (hUV : U.1 ≤ V.1) :
    (complexFibreOriginalSymmetricQuotientDiagram C σ).map
        (homOfLE hUV) ≫ g V = g U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let jV := complexFibreOriginalSymmetricOrderedChartToPair C σ V
  have h : qU ≫ (t ≫ g V) = qU ≫ g U := by
    calc
      qU ≫ (t ≫ g V) = (qU ≫ t) ≫ g V := by rw [Category.assoc]
      _ = (r ≫ qV) ≫ g V := by
        rw [complexFibreOriginalSymmetricQuotientTransition_square C σ hUV]
      _ = r ≫ (qV ≫ g V) := by rw [Category.assoc]
      _ = r ≫ (jV ≫ f) := by rw [hfac V]
      _ = (r ≫ jV) ≫ f := by rw [Category.assoc]
      _ = jU ≫ f := by
        rw [complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hUV]
      _ = qU ≫ g U := (hfac U).symm
  have h' := hcancel U (t ≫ g V) (g U) h
  simpa only [complexFibreOriginalSymmetricQuotientDiagram] using h'

/-- Genuine cocone into the arbitrary NONAFFINE target scheme Y,
obtained from original local factorization and *derived* naturality
on all genuine nested affine opens. -/
noncomputable def complexFibreOriginalSymmetricNonaffineTargetCocone :
    Cocone (complexFibreOriginalSymmetricQuotientDiagram C σ) where
  pt := Y
  ι := {
    app U := g U
    naturality := by
      intro U V h
      exact complexFibreOriginalSymmetricNonaffineChartFactor_natural
        C σ f hf g hfac hcancel h.le
  }

/-- The original global nonaffine target factor is the ACTUAL
colimit scheme morphism of the genuine original quotient chart
diagram; it is not chosen at the level of underlying point sets. -/
noncomputable def complexFibreOriginalSymmetricNonaffineTargetFactor :
    complexFibreOriginalSymmetricGluedScheme C σ ⟶ Y :=
  colimit.desc (complexFibreOriginalSymmetricQuotientDiagram C σ)
    (complexFibreOriginalSymmetricNonaffineTargetCocone
      C σ f hf g hfac hcancel)

/-- The globally descended map has the exact local original
Q_U→Y factors on EVERY quotient chart. -/
theorem complexFibreOriginalSymmetricNonaffineTargetFactor_chart
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricGluedChart C σ U ≫
      complexFibreOriginalSymmetricNonaffineTargetFactor
        C σ f hf g hfac hcancel = g U := by
  exact colimit.ι_desc
    (complexFibreOriginalSymmetricQuotientDiagram C σ)
    (complexFibreOriginalSymmetricNonaffineTargetCocone
      C σ f hf g hfac hcancel) U

/-- Full original GLOBAL factorization q≫barf=f as a MORPHISM OF
SCHEMES, not just pointwise agreement. Uses the genuine original
ordered B_U open cover and its actual scheme identification
B_U≅W_U.toScheme, with no target-affine assumption. -/
theorem complexFibreOriginalSymmetricNonaffineTargetFactor_fac :
    complexFibreOriginalGlobalSymmetricQuotient C σ ≫
      complexFibreOriginalSymmetricNonaffineTargetFactor
        C σ f hf g hfac hcancel = f := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let barf := complexFibreOriginalSymmetricNonaffineTargetFactor
    C σ f hf g hfac hcancel
  apply Scheme.hom_ext_of_forall (q ≫ barf) f
  intro x
  obtain ⟨U,hU⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ x
  let W := complexFibreOriginalSymmetricPairOpen C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let e := complexFibreOriginalSymmetricPairChartIso C σ U
  letI : IsOpenImmersion j :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  have he : e.inv ≫ j = W.ι := by
    change (IsOpenImmersion.isoOfRangeEq j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U)).inv ≫ j = W.ι
    exact IsOpenImmersion.isoOfRangeEq_inv_fac j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U)
  have hj : j ≫ (q ≫ barf) = j ≫ f := by
    calc
      j ≫ (q ≫ barf) = (j ≫ q) ≫ barf := by rw [Category.assoc]
      _ = (complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          complexFibreOriginalSymmetricGluedChart C σ U) ≫ barf := by
            rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
      _ = complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          (complexFibreOriginalSymmetricGluedChart C σ U ≫ barf) := by
            rw [Category.assoc]
      _ = complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          g U := by
            rw [complexFibreOriginalSymmetricNonaffineTargetFactor_chart
              C σ f hf g hfac hcancel U]
      _ = j ≫ f := hfac U
  refine ⟨W, hU, ?_⟩
  calc
    W.ι ≫ (q ≫ barf) = (e.inv ≫ j) ≫ (q ≫ barf) := by rw [he]
    _ = (e.inv ≫ j) ≫ f := by rw [Category.assoc, hj]
    _ = W.ι ≫ f := by rw [he]

/-- Global uniqueness for arbitrary Y follows from exact local
q_U cancellation and the REAL original quotient chart colimit;
no epimorphism of an abstract quotient is assumed. -/
theorem complexFibreOriginalSymmetricNonaffineTargetFactor_cancel
    (a b : complexFibreOriginalSymmetricGluedScheme C σ ⟶ Y)
    (hab : complexFibreOriginalGlobalSymmetricQuotient C σ ≫ a =
      complexFibreOriginalGlobalSymmetricQuotient C σ ≫ b) :
    a = b := by
  apply colimit.hom_ext
  intro U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let i := complexFibreOriginalSymmetricGluedChart C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  apply hcancel U (i ≫ a) (i ≫ b)
  calc
    qU ≫ (i ≫ a) = (qU ≫ i) ≫ a := by rw [Category.assoc]
    _ = (j ≫ q) ≫ a := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
    _ = j ≫ (q ≫ a) := by rw [Category.assoc]
    _ = j ≫ (q ≫ b) := by rw [hab]
    _ = (j ≫ q) ≫ b := by rw [Category.assoc]
    _ = (qU ≫ i) ≫ b := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
    _ = qU ≫ (i ≫ b) := by rw [Category.assoc]

/-- Backward composition of the precise original local producers
gives the ENTIRE nonaffine categorical quotient unique
factorization as a genuine SCHEME MORPHISM. The remaining work
is exactly the production of those local maps/cancellation. -/
theorem complexFibreOriginalSymmetricNonaffineTarget_existsUnique :
    ∃! barf : complexFibreOriginalSymmetricGluedScheme C σ ⟶ Y,
      complexFibreOriginalGlobalSymmetricQuotient C σ ≫ barf = f := by
  refine ⟨complexFibreOriginalSymmetricNonaffineTargetFactor
    C σ f hf g hfac hcancel,
    complexFibreOriginalSymmetricNonaffineTargetFactor_fac
      C σ f hf g hfac hcancel, ?_⟩
  intro other hother
  apply complexFibreOriginalSymmetricNonaffineTargetFactor_cancel
    C σ f hf g hfac hcancel other
    (complexFibreOriginalSymmetricNonaffineTargetFactor
      C σ f hf g hfac hcancel)
  exact hother.trans
    (complexFibreOriginalSymmetricNonaffineTargetFactor_fac
      C σ f hf g hfac hcancel).symm

end ArithCoh.Archimedean
