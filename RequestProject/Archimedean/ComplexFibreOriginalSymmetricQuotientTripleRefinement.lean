import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientOverlap
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairInvariantCocycle

/-!
# STRICT triple-refinement coherence for true original symmetric quotient charts

Let U,V,W be THREE genuine affine opens of the actual original
complex curve X_C. Every pairwise original common open is the TRUE
intersection U∩V etc; separatedness produces them as actual
affine opens. Let R=(U∩V)∩W, the same underlying original triple
intersection with its real affine structure.

For each T⊆T' of these ORIGINAL affines, the previous source
defines the genuine quotient transition
  t_TT': Spec Γ(T×_ℂT)^τ → Spec Γ(T'×_ℂT')^τ,
and its strict triple composition is sourced by the actual
ring maps Γ(-) and pinned scheme Spec functoriality.

This module constructs all three pairwise intermediate affines
T_UV,T_UW,T_VW and the ONE common R. It proves, as equalities
of ACTUAL scheme morphisms, that the routes from Q_R through
the respective pairwise quotient chart to each of Q_U,Q_V,Q_W
agree with the direct maps from Q_R. Thus all pairwise overlap
isomorphisms are compatible on this SAME original triple
refinement, and no arbitrary scalar/cocycle is inserted.

This is the common-refinement predecessor of an effective
scheme gluing datum; it does not claim the final constrained
triple-overlap equality of GlueData' or the global Sym² quotient
has already been constructed.

U source only; no Lean/Lake/CI or kernel verification.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U V W : (complexFibre C σ).affineOpens)

/-- ACTUAL affine original common triple curve open,
equal topologically to U∩V∩W. -/
abbrev complexFibreOriginalSymmetricTripleCurveOpen :
    (complexFibre C σ).affineOpens :=
  complexFibreOriginalAffineOpen_inf C σ
    (complexFibreOriginalAffineOpen_inf C σ U V) W

/-- Literal inclusion R=(U∩V)∩W ⊆ U∩V. -/
theorem complexFibreOriginalSymmetricTriple_le_UV :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤
      (complexFibreOriginalAffineOpen_inf C σ U V).1 :=
  inf_le_left

/-- Literal inclusion R ⊆ U∩W on the SAME original curve. -/
theorem complexFibreOriginalSymmetricTriple_le_UW :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤
      (complexFibreOriginalAffineOpen_inf C σ U W).1 :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

/-- Literal inclusion R ⊆ V∩W on the SAME original curve. -/
theorem complexFibreOriginalSymmetricTriple_le_VW :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤
      (complexFibreOriginalAffineOpen_inf C σ V W).1 :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right

/-- Direct original R→U curve inclusion. -/
theorem complexFibreOriginalSymmetricTriple_le_U :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤ U.1 :=
  (complexFibreOriginalSymmetricTriple_le_UV C σ U V W).trans inf_le_left

/-- Direct original R→V curve inclusion. -/
theorem complexFibreOriginalSymmetricTriple_le_V :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤ V.1 :=
  (complexFibreOriginalSymmetricTriple_le_UV C σ U V W).trans inf_le_right

/-- Direct original R→W curve inclusion. -/
theorem complexFibreOriginalSymmetricTriple_le_W :
    (complexFibreOriginalSymmetricTripleCurveOpen C σ U V W).1 ≤ W.1 :=
  inf_le_right

/-- The Q_R→Q_U morphism through the ACTUAL Q_(U∩V)
is equal to the direct true original Q_R→Q_U morphism. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaUV_toU :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let UV := complexFibreOriginalAffineOpen_inf C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UV
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_UV C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToLeft C σ U V =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_U C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let UV := complexFibreOriginalAffineOpen_inf C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UV
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_UV C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_left C σ U V)

/-- The other edge through Q_(U∩V) ends in the SAME original Q_V. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaUV_toV :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let UV := complexFibreOriginalAffineOpen_inf C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UV
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_UV C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToRight C σ U V =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_V C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let UV := complexFibreOriginalAffineOpen_inf C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UV
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_UV C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_right C σ U V)

/-- Path through Q_(U∩W) agrees with the SAME direct Q_R→Q_U. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaUW_toU :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let UW := complexFibreOriginalAffineOpen_inf C σ U W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UW
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_UW C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToLeft C σ U W =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_U C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let UW := complexFibreOriginalAffineOpen_inf C σ U W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UW
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_UW C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_left C σ U W)

/-- Path through Q_(U∩W) agrees with the direct Q_R→Q_W. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaUW_toW :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let UW := complexFibreOriginalAffineOpen_inf C σ U W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UW
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_UW C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToRight C σ U W =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_W C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let UW := complexFibreOriginalAffineOpen_inf C σ U W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ UW
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_UW C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_right C σ U W)

/-- Path through Q_(V∩W) agrees with the direct Q_R→Q_V. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaVW_toV :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let VW := complexFibreOriginalAffineOpen_inf C σ V W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ VW
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_VW C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToLeft C σ V W =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_V C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let VW := complexFibreOriginalAffineOpen_inf C σ V W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ VW
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_VW C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_left C σ V W)

/-- Path through Q_(V∩W) agrees with the direct Q_R→Q_W. -/
theorem complexFibreOriginalSymmetricTripleTransition_viaVW_toW :
    let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
    let VW := complexFibreOriginalAffineOpen_inf C σ V W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ VW
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
    complexFibreOriginalSymmetricQuotientTransition C σ
        (complexFibreOriginalSymmetricTriple_le_VW C σ U V W) ≫
      complexFibreOriginalSymmetricOverlapToRight C σ V W =
    complexFibreOriginalSymmetricQuotientTransition C σ
      (complexFibreOriginalSymmetricTriple_le_W C σ U V W) := by
  let R := complexFibreOriginalSymmetricTripleCurveOpen C σ U V W
  let VW := complexFibreOriginalAffineOpen_inf C σ V W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ VW
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ R
  exact complexFibreOriginalSymmetricQuotientTransition_comp C σ
    (complexFibreOriginalSymmetricTriple_le_VW C σ U V W)
    (complexFibreOriginalAffineOpen_inf_le_right C σ V W)

end ArithCoh.Archimedean
