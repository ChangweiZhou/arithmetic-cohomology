module

public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomology
public import RequestProject.Archimedean.ComplexFibreAlgebraicLineSheafScalars
public import RequestProject.SheafCohomology.ContinuousPullbackMapNaturality

/-!
# Intrinsic complex linearity of the algebraic-to-analytic cohomology map

Geometric complex constants act by actual endomorphisms of the algebraic line
sheaf. Ext functoriality gives an intrinsic complex module structure on its
cohomology, independent of any analytic comparison. The genuine evaluation
square and naturality of continuous inverse image then prove complex linearity
of the existing algebraic-to-analytic maps, and their Dolbeault realizations.
No scalar structure is transported through a comparison map. No GAGA,
bijectivity, finite-dimensionality, metric, or torsion assertion is used.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

open AffineSchemePoint

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (L : C.X.Modules)

local instance algebraicAnalyticCohomologyScalarsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The geometric scalar endomorphism of the actual algebraic sheaf is unital. -/
theorem complexFibreAlgebraicLineSheafScalar_one :
    complexFibreAlgebraicLineSheafScalar C σ L 1 = 𝟙 _ := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change Γ(complexLine C σ L, U.unop) at s
  change (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom 1 • s = s
  rw [map_one, one_smul]

/-- The actual geometric scalar morphisms respect multiplication. -/
theorem complexFibreAlgebraicLineSheafScalar_mul (a b : ℂ) :
    complexFibreAlgebraicLineSheafScalar C σ L (a * b) =
      complexFibreAlgebraicLineSheafScalar C σ L b ≫
        complexFibreAlgebraicLineSheafScalar C σ L a := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change Γ(complexLine C σ L, U.unop) at s
  change (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom (a * b) • s =
    (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom a •
      ((affineSectionScalarMap (complexFibreMap C σ) U.unop).hom b • s)
  rw [map_mul, mul_smul]

/-- The actual geometric scalar morphisms respect addition. -/
theorem complexFibreAlgebraicLineSheafScalar_add (a b : ℂ) :
    complexFibreAlgebraicLineSheafScalar C σ L (a + b) =
      complexFibreAlgebraicLineSheafScalar C σ L a +
        complexFibreAlgebraicLineSheafScalar C σ L b := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change Γ(complexLine C σ L, U.unop) at s
  change (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom (a + b) • s =
    (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom a • s +
      (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom b • s
  rw [map_add, add_smul]

/-- The geometric zero scalar is the actual zero sheaf endomorphism. -/
theorem complexFibreAlgebraicLineSheafScalar_zero :
    complexFibreAlgebraicLineSheafScalar C σ L 0 = 0 := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change Γ(complexLine C σ L, U.unop) at s
  change (affineSectionScalarMap (complexFibreMap C σ) U.unop).hom 0 • s = 0
  rw [map_zero, zero_smul]

/-- Intrinsic complex scalars on actual algebraic line-sheaf cohomology,
constructed only from geometric scalar sheaf maps and Ext functoriality. -/
instance complexFibreAlgebraicLineSheafHModule (q : ℕ)
    (U : (complexFibre C σ).Opens) :
    Module ℂ ((modAb (complexLine C σ L)).H' q U) where
  smul a x := H'map (complexFibreAlgebraicLineSheafScalar C σ L a) q U x
  one_smul x := by
    change H'map (complexFibreAlgebraicLineSheafScalar C σ L 1) q U x = x
    rw [complexFibreAlgebraicLineSheafScalar_one]
    exact H'map_id _ _ _ x
  mul_smul a b x := by
    change H'map (complexFibreAlgebraicLineSheafScalar C σ L (a * b)) q U x =
      H'map (complexFibreAlgebraicLineSheafScalar C σ L a) q U
        (H'map (complexFibreAlgebraicLineSheafScalar C σ L b) q U x)
    rw [complexFibreAlgebraicLineSheafScalar_mul]
    exact H'map_comp _ _ _ _ x
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul a b x := by
    change H'map (complexFibreAlgebraicLineSheafScalar C σ L (a + b)) q U x =
      H'map (complexFibreAlgebraicLineSheafScalar C σ L a) q U x +
        H'map (complexFibreAlgebraicLineSheafScalar C σ L b) q U x
    rw [complexFibreAlgebraicLineSheafScalar_add]
    exact H'map_add _ _ _ _ x
  zero_smul x := by
    change H'map (complexFibreAlgebraicLineSheafScalar C σ L 0) q U x = 0
    rw [complexFibreAlgebraicLineSheafScalar_zero]
    exact H'map_zero _ _ _ _ x

/-- The intrinsic action is literally the cohomology action of the actual
geometric scalar sheaf morphism. -/
theorem complexFibreAlgebraicLineSheafH_smul_def (q : ℕ)
    (U : (complexFibre C σ).Opens) (a : ℂ)
    (x : (modAb (complexLine C σ L)).H' q U) :
    a • x = H'map (complexFibreAlgebraicLineSheafScalar C σ L a) q U x := rfl

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- Actual evaluation commutes with the intrinsic complex scalar actions
on algebraic and analytic cohomology in every degree and open. -/
theorem complexFibreAlgebraicAnalyticCohomologyMap_smul (q : ℕ)
    (U : (complexFibre C σ).Opens) (a : ℂ)
    (x : (modAb (complexLine C σ L)).H' q U) :
    complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L q U (a • x) =
      a • complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L q U x := by
  exact continuousSheafCohomologyMap_natural (complexFibreAnalytificationMap C σ)
    (complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L)
    (complexFibreAlgebraicLineSheafEvaluation C σ hSmooth L)
    (complexFibreAlgebraicLineSheafScalar C σ L a)
    (complexFibreModuleSheafScalarAdditive C σ
      (complexFibreHolomorphicLineSheaf C σ hSmooth L) a)
    (complexFibreAlgebraicLineSheafEvaluation_scalar C σ L hSmooth a) q U x

/-- The existing genuine comparison map bundled with its proved complex
linearity for independently defined source and target scalar structures. -/
def complexFibreAlgebraicAnalyticCohomologyLinearMap (q : ℕ)
    (U : (complexFibre C σ).Opens) :
    (modAb (complexLine C σ L)).H' q U →ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q
        (complexFibreAlgebraicOpenPreimage C σ U) where
  __ := complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L q U
  map_smul' := complexFibreAlgebraicAnalyticCohomologyMap_smul C σ L hSmooth q U

/-- Forgetting the linear structure gives exactly the checked additive map. -/
theorem complexFibreAlgebraicAnalyticCohomologyLinearMap_toAddMonoidHom (q : ℕ)
    (U : (complexFibre C σ).Opens) :
    (complexFibreAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth q U).toAddMonoidHom =
      complexFibreAlgebraicAnalyticCohomologyMap C σ hSmooth L q U := rfl

/-- The genuine global comparison as a complex linear map. -/
def complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap (q : ℕ) :
    (modAb (complexLine C σ L)).H' q ⊤ →ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' q ⊤ :=
  complexFibreAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth q ⊤

/-- The actual algebraic-to-Dolbeault map in degree zero is complex linear. -/
def complexFibreAlgebraicToDolbeaultH0Linear :
    (modAb (complexLine C σ L)).H' 0 ⊤ →ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 :=
  (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm.toLinearMap.comp
    (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 0)

/-- The actual algebraic-to-Dolbeault map in degree one is complex linear. -/
def complexFibreAlgebraicToDolbeaultH1Linear (hL : LocallyRankOne L) :
    (modAb (complexLine C σ L)).H' 1 ⊤ →ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L hL).symm.toLinearMap.comp
    (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C σ L hSmooth 1)

/-- The linear degree-zero realization retains the actual checked map. -/
theorem complexFibreAlgebraicToDolbeaultH0Linear_toAddMonoidHom :
    (complexFibreAlgebraicToDolbeaultH0Linear C σ L hSmooth).toAddMonoidHom =
      complexFibreAlgebraicToDolbeaultH0 C σ hSmooth L := rfl

/-- The linear degree-one realization retains the actual checked map. -/
theorem complexFibreAlgebraicToDolbeaultH1Linear_toAddMonoidHom (hL : LocallyRankOne L) :
    (complexFibreAlgebraicToDolbeaultH1Linear C σ L hSmooth hL).toAddMonoidHom =
      complexFibreAlgebraicToDolbeaultH1 C σ hSmooth L hL := rfl

end ArithCoh.Archimedean
