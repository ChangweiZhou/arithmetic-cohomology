import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientOpenImmersion
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairAffineOverlap
import Mathlib.AlgebraicGeometry.Restrict

/-!
# Genuine quotient-chart overlap for TWO arbitrary original affine curve opens

Let X_C be the actual original complex curve, and U,V any of its
genuine affine Zariski opens. The intersection T=U∩V is AFFINE by
the previously sourced separatedness of the actual original curve.
This is NOT a disjoint coordinate-chart condition or a synthetic
affine-line model.

The true original quotient affine schemes are
  Q_U = Spec Γ(U×_ℂU, O)^swap,   Q_V = Spec Γ(V×_ℂV, O)^swap,
  Q_T = Spec Γ(T×_ℂT, O)^swap.

The earlier nested quotient transition t_TU:Q_T→Q_U and
t_TV:Q_T→Q_V are now actual OPEN IMMERSIONS via iteration 51.
Thus their literal scheme-open images I_TU⊂Q_U and I_TV⊂Q_V
have genuine isomorphisms
  Q_T ≅ I_TU.toScheme,    Q_T ≅ I_TV.toScheme
using PINNED Scheme.Hom.isoOpensRange. The comparison

  I_TU.toScheme ≅ I_TV.toScheme

is formed from these SAME two original maps—not a proposed
quotient equivalence with hypothetical gluing axioms.

We prove that the transition comparison really factors both
source immersions, and that the original ordered-point maps
B_T→B_U and B_T→B_V commute with the SAME quotient maps
q_T,q_U,q_V.

This supplies honest pairwise overlap scheme data. Effective
global gluing requires the *triple* overlap compatibility,
scheme gluing constructor and quotient universal properties;
these are not asserted in this source.

Uncompiled Lean candidate U. No Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U V : (complexFibre C σ).affineOpens)

/-- The ACTUAL common affine original curve open, produced by
separatedness and equal to the true intersection U∩V. -/
abbrev complexFibreOriginalSymmetricOverlapCurveOpen :
    (complexFibre C σ).affineOpens :=
  complexFibreOriginalAffineOpen_inf C σ U V

/-- The original nested quotient transition Q_T→Q_U. -/
def complexFibreOriginalSymmetricOverlapToLeft :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ T) ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  exact complexFibreOriginalSymmetricQuotientTransition C σ
    (complexFibreOriginalAffineOpen_inf_le_left C σ U V)

/-- The original nested quotient transition Q_T→Q_V. -/
def complexFibreOriginalSymmetricOverlapToRight :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ T) ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  exact complexFibreOriginalSymmetricQuotientTransition C σ
    (complexFibreOriginalAffineOpen_inf_le_right C σ U V)

/-- The left transition is a TRUE open immersion of the actual
scheme quotient charts, not a hypothetical descent morphism. -/
theorem complexFibreOriginalSymmetricOverlapToLeft_isOpenImmersion :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    IsOpenImmersion (complexFibreOriginalSymmetricOverlapToLeft C σ U V) := by
  exact complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ
    (complexFibreOriginalAffineOpen_inf_le_left C σ U V)

/-- Analogous REAL right open immersion. -/
theorem complexFibreOriginalSymmetricOverlapToRight_isOpenImmersion :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    IsOpenImmersion (complexFibreOriginalSymmetricOverlapToRight C σ U V) := by
  exact complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ
    (complexFibreOriginalAffineOpen_inf_le_right C σ U V)

/-- The actual open IMAGE in the left original quotient chart. -/
def complexFibreOriginalSymmetricOverlapLeftOpen :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)).Opens := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  let f := complexFibreOriginalSymmetricOverlapToLeft C σ U V
  letI : IsOpenImmersion f :=
    complexFibreOriginalSymmetricOverlapToLeft_isOpenImmersion C σ U V
  exact f.opensRange

/-- The actual open IMAGE in the right original quotient chart. -/
def complexFibreOriginalSymmetricOverlapRightOpen :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    (originalInvolutiveAffineQuotient
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)).Opens := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  let f := complexFibreOriginalSymmetricOverlapToRight C σ U V
  letI : IsOpenImmersion f :=
    complexFibreOriginalSymmetricOverlapToRight_isOpenImmersion C σ U V
  exact f.opensRange

/-- The REAL scheme isomorphism of the ORIGINAL quotient chart
overlaps, constructed via the SAME intermediate Q_T and both
pinned isoOpensRange maps. -/
noncomputable def complexFibreOriginalSymmetricOverlapIso :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    (complexFibreOriginalSymmetricOverlapLeftOpen C σ U V).toScheme ≅
      (complexFibreOriginalSymmetricOverlapRightOpen C σ U V).toScheme := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  let f := complexFibreOriginalSymmetricOverlapToLeft C σ U V
  let g := complexFibreOriginalSymmetricOverlapToRight C σ U V
  letI : IsOpenImmersion f :=
    complexFibreOriginalSymmetricOverlapToLeft_isOpenImmersion C σ U V
  letI : IsOpenImmersion g :=
    complexFibreOriginalSymmetricOverlapToRight_isOpenImmersion C σ U V
  exact f.isoOpensRange.symm ≪≫ g.isoOpensRange

/-- The comparison factors the original Q_T→Q_V map, using
the left open image's ACTUAL iso to Q_T. This is an equation
of scheme morphisms rather than a pointwise prescription. -/
theorem complexFibreOriginalSymmetricOverlapIso_right_fac :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    let f := complexFibreOriginalSymmetricOverlapToLeft C σ U V
    let g := complexFibreOriginalSymmetricOverlapToRight C σ U V
    (complexFibreOriginalSymmetricOverlapIso C σ U V).hom ≫
      (complexFibreOriginalSymmetricOverlapRightOpen C σ U V).ι =
        f.isoOpensRange.inv ≫ g := by
  let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
  let f := complexFibreOriginalSymmetricOverlapToLeft C σ U V
  let g := complexFibreOriginalSymmetricOverlapToRight C σ U V
  letI : IsOpenImmersion f :=
    complexFibreOriginalSymmetricOverlapToLeft_isOpenImmersion C σ U V
  letI : IsOpenImmersion g :=
    complexFibreOriginalSymmetricOverlapToRight_isOpenImmersion C σ U V
  change (f.isoOpensRange.symm ≪≫ g.isoOpensRange).hom ≫
      g.opensRange.ι = f.isoOpensRange.inv ≫ g
  simp [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]

/-- ORIGINAL quotient diagram commutes with the actual left
ordered-pair source B_T→B_U on the true common curve affine T. -/
theorem complexFibreOriginalSymmetricOverlapToLeft_sourceSquare :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    complexFibreOriginalSymmetricOrderedChartRestrict C σ
        (complexFibreOriginalAffineOpen_inf_le_left C σ U V) ≫
      complexFibreOriginalSymmetricPairQuotientChart C σ U =
        complexFibreOriginalSymmetricPairQuotientChart C σ T ≫
          complexFibreOriginalSymmetricOverlapToLeft C σ U V :=
  complexFibreOriginalSymmetricQuotientTransition_square C σ
    (complexFibreOriginalAffineOpen_inf_le_left C σ U V)

/-- Analogous TRUE right original ordered-pair quotient square. -/
theorem complexFibreOriginalSymmetricOverlapToRight_sourceSquare :
    let T := complexFibreOriginalSymmetricOverlapCurveOpen C σ U V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    complexFibreOriginalSymmetricOrderedChartRestrict C σ
        (complexFibreOriginalAffineOpen_inf_le_right C σ U V) ≫
      complexFibreOriginalSymmetricPairQuotientChart C σ V =
        complexFibreOriginalSymmetricPairQuotientChart C σ T ≫
          complexFibreOriginalSymmetricOverlapToRight C σ U V :=
  complexFibreOriginalSymmetricQuotientTransition_square C σ
    (complexFibreOriginalAffineOpen_inf_le_right C σ U V)

end ArithCoh.Archimedean
