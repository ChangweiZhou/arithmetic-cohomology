module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineSheafEvaluation
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison
public import RequestProject.SheafCohomology.ContinuousPullback

/-!
# The actual algebraic-to-analytic cohomology map

Openwise evaluation of actual algebraic line sections gives the sheaf map.
Exact continuous inverse image and its proved free-representable comparison
then induce maps on actual Ext-defined sheaf cohomology in every degree/open.
The checked analytic Dolbeault comparisons supply genuine global degree-zero
and degree-one maps into the actual Dolbeault complex.

Global bijectivity is not assumed or concluded. It is the separate GAGA
comparison theorem; no integral torsion, Hodge norm or metric comparison is
inferred from these maps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance algebraicAnalyticCohomologyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The algebraic small open site has its ordinary Grothendieck category of
additive sheaves, supplying actual Ext without a geometric hypothesis. -/
instance complexFibreAlgebraicSheaves_isGrothendieckAbelian :
    IsGrothendieckAbelian.{0}
      (Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat) := by
  letI : IsGrothendieckAbelian.{0} AddCommGrpCat :=
    IsGrothendieckAbelian.of_equivalence
      (forget₂ (ModuleCat ℤ) AddCommGrpCat).asEquivalence
  infer_instance

/-- The genuine cohomology map induced by actual algebraic section evaluation. -/
def complexFibreAlgebraicAnalyticCohomologyMap (q : ℕ)
    (U : (complexFibre C σ).Opens) :
    (modAb (complexLine C σ L)).H' q U →+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q
        (complexFibreAlgebraicOpenPreimage C σ U) :=
  continuousSheafCohomologyMap (complexFibreAnalytificationMap C σ)
    (modAb (complexLine C σ L))
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L)
    (complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L) q U

/-- The global algebraic-to-analytic map uses the literal top-open inverse image. -/
def complexFibreGlobalAlgebraicAnalyticCohomologyMap (q : ℕ) :
    (modAb (complexLine C σ L)).H' q ⊤ →+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q ⊤ :=
  complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L q ⊤

/-- Actual algebraic degree-zero cohomology maps to the actual Dolbeault kernel. -/
def complexFibreAlgebraicToDolbeaultH0 :
    (modAb (complexLine C σ L)).H' 0 ⊤ →+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 :=
  (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm.toLinearMap.toAddMonoidHom.comp
    (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 0)

/-- Actual algebraic degree-one cohomology maps to genuine Dolbeault H¹.
This construction does not assert GAGA bijectivity of the map. -/
def complexFibreAlgebraicToDolbeaultH1 (hL : LocallyRankOne L) :
    (modAb (complexLine C σ L)).H' 1 ⊤ →+
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).symm.toLinearMap.toAddMonoidHom.comp
    (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1)

/-- The degree-zero map realizes exactly its specified analytic cohomology class. -/
theorem complexFibreAlgebraicToDolbeaultH0_realization
    (x : (modAb (complexLine C σ L)).H' 0 ⊤) :
    complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L
      (complexFibreAlgebraicToDolbeaultH0 C σ hSmooth L x) =
        complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 0 x :=
  (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).apply_symm_apply _

/-- The degree-one map realizes exactly its specified analytic cohomology class. -/
theorem complexFibreAlgebraicToDolbeaultH1_realization (hL : LocallyRankOne L)
    (x : (modAb (complexLine C σ L)).H' 1 ⊤) :
    complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL
      (complexFibreAlgebraicToDolbeaultH1 C σ hSmooth L hL x) =
        complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1 x :=
  (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).apply_symm_apply _

end ArithCoh.Archimedean
