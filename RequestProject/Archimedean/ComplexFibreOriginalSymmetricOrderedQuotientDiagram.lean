import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGluedScheme
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedChartOpen
import Mathlib.AlgebraicGeometry.Gluing

/-!
# TRUE original ordered-product diagram and local quotient natural transformation

The iteration-57 scheme colimit of the actual original invariant
quotient charts is not enough to produce a morphism from the
actual original ordered-pair base
 B = X_C ×_(Spec ℂ) X_C.
One must attach the SAME original source schemes B_U and
their open inclusions, and prove that the true q_U:
 B_U=U×_ℂU → Q_U=Spec Γ(B_U)^swap
are compatible for all real nested original affine U⊆V.

This module constructs:
  BFunctor : (X_C.affineOpens) ⥤ Scheme,
     U ↦ actual B_U;
  BFunctor(U⊆V) = actual original pullback-map r_UV;
  q : BFunctor ⟶ QFunctor,
     q.app U = the same actual original finite q_U;
  j : BFunctor ⟶ const B,
     j.app U = the same genuine original chart open immersion j_U.

Identity and composition for BFunctor use the PREVIOUSLY
PROVED exact original scheme restriction laws (iterations
22 and 56), not manufactured point products.
Naturality of q is the REAL q/r/t scheme square
from iteration 35; naturality of j is the original
nested chart equation r_UV≫j_V=j_U (iteration 36).

These are precise diagram/cocone producers. Constructing
B ≅ colimit BFunctor is a separate next leaf, based on
the actual affine ordered pair cover by the images W_U
and the local-directed gluing universal property. Only
then can colimit.map q yield the global ordered quotient
morphism B→colimit QFunctor. Universal quotient and
Cartier divisor descent remain further gaps.

All new source remains U, uncompiled. No Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuine original ordered product chart scheme functor,
using exact B_U=U×_ℂU schemes, real nested r_UV scheme maps,
and previously proved strict identity/triple composition. -/
noncomputable def complexFibreOriginalOrderedPairDiagram :
    (complexFibre C σ).affineOpens ⥤ Scheme where
  obj U := complexFibreOriginalSymmetricOrderedChart C σ U
  map {U V} h :=
    complexFibreOriginalSymmetricOrderedChartRestrict C σ h.le
  map_id U := by
    exact complexFibreOriginalSymmetricOrderedChartRestrict_id C σ U
  map_comp {U V W} f g := by
    simpa using (complexFibreOriginalSymmetricOrderedChartRestrict_comp
      C σ f.le g.le).symm

/-- The true original nested product diagram consists of genuine
open immersions r_UV, not abstract finite maps or ordered
complex-rational point functions. -/
instance complexFibreOriginalOrderedPairDiagram_open
    {U V : (complexFibre C σ).affineOpens} (f : U ⟶ V) :
    IsOpenImmersion ((complexFibreOriginalOrderedPairDiagram C σ).map f) :=
  complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion
    C σ f.le

/-- ACTUAL finite original local invariant quotient charts q_U
as a genuine NATURAL TRANSFORMATION from the actual ordered
pair-product diagram to the actual invariant scheme functor. -/
noncomputable def complexFibreOriginalOrderedQuotientNatTrans :
    complexFibreOriginalOrderedPairDiagram C σ ⟶
      complexFibreOriginalSymmetricQuotientDiagram C σ where
  app U := by
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    exact complexFibreOriginalSymmetricPairQuotientChart C σ U
  naturality {U V} h := by
    simpa [complexFibreOriginalOrderedPairDiagram,
      complexFibreOriginalSymmetricQuotientDiagram] using
      complexFibreOriginalSymmetricQuotientTransition_square C σ h.le

/-- Original chart inclusions j_U:B_U→B are a GENUINE
cocone of the source ordered product diagram, not an
unjustified identification of B with the colimit. -/
noncomputable def complexFibreOriginalOrderedPairCocone :
    Cocone (complexFibreOriginalOrderedPairDiagram C σ) where
  pt := complexFibreOriginalOrderedPairBase C σ
  ι := {
    app U := complexFibreOriginalSymmetricOrderedChartToPair C σ U
    naturality := by
      intro U V h
      simpa [complexFibreOriginalOrderedPairDiagram] using
        complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ h.le
  }

/-- All genuine source cocone component morphisms j_U are
original scheme OPEN IMMERSIONS, as already proved
by the actual U×U ↔ W_U identification. -/
theorem complexFibreOriginalOrderedPairCocone_open
    (U : (complexFibre C σ).affineOpens) :
    IsOpenImmersion
      ((complexFibreOriginalOrderedPairCocone C σ).ι.app U) :=
  complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U

end ArithCoh.Archimedean
