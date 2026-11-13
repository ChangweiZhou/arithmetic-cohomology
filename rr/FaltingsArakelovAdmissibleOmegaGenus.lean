import FaltingsArakelovAdmissibleOmegaResidue
import FaltingsOriginalGenericGenus03
import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafLinearComparison
import RequestProject.Archimedean.ComplexFibreComplementaryFiniteDimensional
import RequestProject.Archimedean.ComplexFibreUnitCorrectedHolomorphicForms
import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition
import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric

/-! # M4 (G05) follow-up: `ArakelovOmegaGenusComparison` reduced to GAGA in degree one

`ArakelovOmegaGenusComparison` is `dim_K H¹(X_K, O) = dim_ℂ H⁰(X_σ, Ω¹)`. The chain is
1. flat base change `dim_K H¹(X_K, O) = dim_ℂ H¹(X_σ, O)`: proved in the tree
   (`originalArithmeticUnitComplexH1_finrank`, rr/FaltingsOriginalGenericGenus03.lean);
2. **GAGA in degree one for `O`, rank form**: `dim_ℂ H¹(X_σ, O) = dim_ℂ H¹_∂̄(X_σ, O)`;
3. sheaf `H¹_an(O) ≅` Dolbeault `H¹(O)` (`complexFibreLineDolbeaultH1LinearEquivSheafH1`);
4. analytic Serre/Hodge `dim H¹_∂̄(O) = dim` of the holomorphic one-forms
   (`complexFibreComplementaryHolomorphic_finrank_eq_h1`,
   `complexFibreComplementaryUnitCorrectionEquiv`).

Only step 2 is open. The existing GAGA files do not give it unconditionally:
`GagaFiniteRankBridge` assumes the rank equality and H¹ injectivity, `GagaSerreDualityBridge`
assumes an algebraic perfect Serre pairing and its naturality, and
`Theorem1ActualAnalyticSerreGaga` still has the four gates listed in its header (canonical
adjunction for `ω ⊗ L⁻¹`, the algebraic Serre pairing, trace naturality, H⁰ algebraization
for the dual bundle). Moreover the comparison map itself
(`complexFibreGlobalAlgebraicAnalyticCohomologyMap`, RequestProject/Archimedean/
ComplexFibreAlgebraicAnalyticCohomology.lean) is not built in HEAD: its dependency
RequestProject/SheafCohomology/ContinuousPullback.lean fails to compile (instance-synthesis
errors from line 32 on). Step 2 is therefore isolated, in a form that uses only built objects,
as the named Prop `ArakelovGagaH1UnitFinrank`; `arakelovOmegaGenusComparison_of_gagaH1` proves
the comparison from it. (Once the comparison map builds, bijectivity of it gives this Prop.)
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

/-- **Named Prop (NOT proved): GAGA in degree one for `O` on `X_σ`, rank form.**
`dim_ℂ H¹(X_σ, O) = dim_ℂ H¹_∂̄(X_σ^an, O)`, where the left side is the algebraic sheaf
cohomology of the complex fibre with its base `ℂ`-structure. -/
def ArakelovGagaH1UnitFinrank : Prop :=
  Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
    Module.finrank ℂ ((complexFibreLineDolbeaultComplex C₀ σ hSmooth O).homology 1)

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
`ArakelovGagaH1UnitFinrank`). -/
theorem arakelovOmegaGenusComparison_of_gagaH1 (hG : ArakelovGagaH1UnitFinrank C σ hSmooth) :
    ArakelovOmegaGenusComparison C σ hSmooth := by
  unfold ArakelovOmegaGenusComparison ArakelovOmegaMetric.genus
  rw [← originalArithmeticUnitComplexH1_finrank C₀ σ, hG]
  exact arakelovDolbeaultH1_finrank_eq_genus C σ hSmooth

end ArithCoh.Faltings.RiemannRochConstruction
