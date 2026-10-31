import FaltingsArakelovAdmissibleOmegaResidue
import FaltingsOriginalGenericGenus03
import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars
import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison
import RequestProject.Archimedean.ComplexFibreComplementaryFiniteDimensional
import RequestProject.Archimedean.ComplexFibreUnitCorrectedHolomorphicForms
import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition
import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-! # M4 (G05) follow-up: `ArakelovOmegaGenusComparison` reduced to GAGA in degree one

`ArakelovOmegaGenusComparison` is `dim_K H¹(X_K, O) = dim_ℂ H⁰(X_σ, Ω¹)`. The chain is
1. flat base change `dim_K H¹(X_K, O) = dim_ℂ H¹(X_σ, O)`: proved in the tree
   (`originalArithmeticUnitComplexH1_finrank`, rr/FaltingsOriginalGenericGenus03.lean);
2. **GAGA in degree one for `O`**: the actual algebraic-to-analytic map
   `complexFibreGlobalAlgebraicAnalyticCohomologyMap … O 1` is bijective;
3. sheaf `H¹_an(O) ≅` Dolbeault `H¹(O)` (`complexFibreLineDolbeaultH1LinearEquivSheafH1`);
4. analytic Serre/Hodge `dim H¹_∂̄(O) = dim` of the holomorphic one-forms
   (`complexFibreComplementaryHolomorphic_finrank_eq_h1`,
   `complexFibreComplementaryUnitCorrectionEquiv`).

Only step 2 is open. The existing GAGA files do not give it unconditionally:
`GagaFiniteRankBridge` assumes the rank equality and H¹ injectivity, `GagaSerreDualityBridge`
assumes an algebraic perfect Serre pairing and its naturality, and
`Theorem1ActualAnalyticSerreGaga` still has the four gates listed in its header (canonical
adjunction for `ω ⊗ L⁻¹`, the algebraic Serre pairing, trace naturality, H⁰ algebraization
for the dual bundle). Step 2 is therefore isolated as the named Prop `ArakelovGagaH1Unit`, and
`arakelovOmegaGenusComparison_of_gagaH1` proves the comparison from it.

The glue proved here is `arakelovBaseAct_eq_scalar`: the base-ring `ℂ`-action on `HR` (by
`baseAct (baseHom …)`) is the intrinsic geometric action used by the comparison map.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Geom
  ArithCoh.SheafCoh
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovGenusPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- **Named Prop (NOT proved): GAGA in degree one for `O` on `X_σ`.** The actual
algebraic-to-analytic cohomology map `H¹(X_σ, O) → H¹(X_σ^an, O)` is bijective. This is the
`injH1`/`surjH1` part of `GagaComparisonData` for `L = O`. -/
def ArakelovGagaH1Unit : Prop :=
  Function.Bijective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) 1)

/-- The base-ring action on `HR` is the intrinsic geometric scalar action. -/
theorem arakelovBaseAct_eq_scalar (a : ℂ) :
    baseAct (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) a =
      complexFibreAlgebraicLineSheafScalar C₀ σ O a := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change baseSec (baseHom (complexFibreMap C₀ σ)) U.unop a • s =
    (affineSectionScalarMap (complexFibreMap C₀ σ) U.unop) a • s
  congr 1
  unfold baseSec baseHom affineSectionScalarMap
  simp only [resO, RingHom.coe_comp, Function.comp_apply, CommRingCat.comp_apply]
  rw [Scheme.Hom.appLE]
  simp only [CommRingCat.comp_apply]
  rfl

/-- The algebraic-to-Dolbeault map in degree one as a `ℂ`-linear map out of `HR`. -/
def arakelovGagaH1HRLinear :
    HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1 →ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C₀ σ hSmooth O).homology 1 where
  toFun x := complexFibreAlgebraicToDolbeaultH1Linear C₀ σ O hSmooth
    (complexFibreUnitLine_locallyRankOne C₀ σ) x
  map_add' x y := map_add (complexFibreAlgebraicToDolbeaultH1Linear C₀ σ O hSmooth
    (complexFibreUnitLine_locallyRankOne C₀ σ)) x y
  map_smul' a x := by
    have h : (a • x : HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
        (a • (show (modAb (complexLine C₀ σ O)).H' 1 ⊤ from x)) := by
      rw [RH.smul_def, complexFibreAlgebraicLineSheafH_smul_def]
      change H'map (baseAct (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) a) 1 ⊤ x = _
      rw [arakelovBaseAct_eq_scalar]
    rw [h, map_smul]
    rfl

/-- The dimension of the analytic `H¹_∂̄(X_σ, O)` is the analytic genus. -/
theorem arakelovDolbeaultH1_finrank_eq_genus :
    Module.finrank ℂ ((complexFibreLineDolbeaultComplex C₀ σ hSmooth O).homology 1) =
      complexFibreAnalyticGenus C₀ σ hSmooth := by
  let P := complexFibreCanonicalUnitPartition C₀ σ hSmooth
  let A := complexFibreSmoothAreaDensityOfPartition C₀ σ hSmooth O P
  let H := complexFibreCanonicalUnitMetric C₀ σ hSmooth
  change Module.finrank ℂ (ComplexFibreIntegratedH1 C₀ σ hSmooth O P A H) = _
  exact (complexFibreComplementaryHolomorphic_finrank_eq_h1 C₀ σ hSmooth O P A H).symm.trans
    (complexFibreComplementaryUnitCorrectionEquiv C₀ σ hSmooth).finrank_eq

/-- **`ArakelovOmegaGenusComparison` from GAGA in degree one** (conditional on the named Prop
`ArakelovGagaH1Unit`). -/
theorem arakelovOmegaGenusComparison_of_gagaH1 (hG : ArakelovGagaH1Unit C σ hSmooth) :
    ArakelovOmegaGenusComparison C σ hSmooth := by
  have hbij : Function.Bijective (arakelovGagaH1HRLinear C σ hSmooth) := by
    change Function.Bijective ((complexFibreLineDolbeaultH1LinearEquivSheafH1 C₀ σ hSmooth O
      (complexFibreUnitLine_locallyRankOne C₀ σ)).symm ∘
        complexFibreGlobalAlgebraicAnalyticCohomologyMap C₀ σ hSmooth O 1)
    exact (LinearEquiv.bijective _).comp hG
  unfold ArakelovOmegaGenusComparison ArakelovOmegaMetric.genus
  rw [← originalArithmeticUnitComplexH1_finrank C₀ σ, ← arakelovDolbeaultH1_finrank_eq_genus C σ hSmooth]
  exact (LinearEquiv.ofBijective _ hbij).finrank_eq

end ArithCoh.Faltings.RiemannRochConstruction
