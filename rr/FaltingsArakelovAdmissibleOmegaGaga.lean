import FaltingsArakelovAdmissibleOmegaGenus
import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars
import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticH0
import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0
import RequestProject.Archimedean.ComplexFibreSmoothLineMetric
import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore

/-! # M4 (G05) follow-up: `ArakelovGagaH1UnitFinrank` and GAGA in degree one

Now that RequestProject/SheafCohomology/ContinuousPullback.lean compiles, the actual
algebraic-to-analytic map `complexFibreGlobalAlgebraicAnalyticCohomologyMap` is built.

Proved here:
* `arakelovBaseAct_eq_scalar`: the base `ℂ`-action on `HR` (via `baseAct (baseHom …)`) is the
  intrinsic geometric action of `ComplexFibreAlgebraicAnalyticCohomologyScalars`, so
  `finrank_ℂ HR = finrank_ℂ H'` (`arakelovHR_finrank_eq`);
* `arakelovGagaH1UnitFinrank_of_bijective`: bijectivity of the actual map on `H¹(O)`
  (`ArakelovGagaH1Unit`) gives `ArakelovGagaH1UnitFinrank`;
* `arakelovOmegaH0_finrank_le`: `h⁰_alg(ω) ≤ h⁰_an(ω)`, from the proved H⁰ injectivity and the
  analytic finiteness (one half of H⁰-GAGA for `ω = omegaAdj`);
* `arakelovGagaH1UnitFinrank_of_serre`: the dimension route
  `h¹_alg(O) = h⁰_alg(ω) = h⁰_an(ω) = g_an = h¹_∂̄(O)`.

## What remains (named Props, NOT proved)

The bijectivity of the H¹ map is research-scale relative to this tree; every route needs an input
that compares algebraic and analytic objects beyond H⁰ injectivity. The dimension route isolates:
* `ArakelovAlgebraicSerreDualityRank` (research-scale): algebraic Serre duality on `X_σ` in rank
  form, `h¹_alg(O) = h⁰_alg(ω)`. Not in the tree; the relative form (A06) is owned by the Deligne
  session.
* `ArakelovOmegaH0AlgebraicRank` (research-scale, the GAGA direction): `h⁰_an(ω) ≤ h⁰_alg(ω)`,
  i.e. every holomorphic one-form is algebraic. The other inequality is proved.
* `ArakelovOmegaDolbeaultH0Forms` (infrastructure): `h⁰_∂̄(ω) = dim` of the unit-corrected
  holomorphic one-forms, i.e. the analytic line of `omegaAdj` is the holomorphic cotangent line.
  It needs the frame comparison `omegaAdj ≅ Ω¹` at the level of the analytic coefficient
  transitions (the point-level version is `arakelovOmegaFrameChartCompatible_holds`).

The alternative Serre-pairing route (`theorem1_gagaH1_bijective_of_actual_analytic_serre`) needs,
in addition, the algebraic perfect pairing and its trace naturality against the analytic oriented
integral; it gives bijectivity, not only the rank.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.Geom
  ArithCoh.SheafCoh
namespace ArithCoh.Faltings.RiemannRochConstruction

section General
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (L : C.X.Modules)

/-- The base-ring action on `HR` is the intrinsic geometric scalar action. -/
theorem arakelovBaseAct_eq_scalar (a : ℂ) :
    baseAct (baseHom (complexFibreMap C σ)) (complexLine C σ L) a =
      complexFibreAlgebraicLineSheafScalar C σ L a := by
  apply CategoryTheory.Sheaf.Hom.ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  change Γ(complexLine C σ L, U.unop) at s
  change baseSec (baseHom (complexFibreMap C σ)) U.unop a • s =
    (affineSectionScalarMap (complexFibreMap C σ) U.unop) a • s
  congr 1
  unfold baseSec baseHom affineSectionScalarMap
  rw [Scheme.Hom.appLE]
  rfl

/-- `HR` with its base `ℂ`-structure is `H'` with the intrinsic structure. -/
def arakelovHRLinearEquiv (q : ℕ) :
    HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) q ≃ₗ[ℂ]
      (modAb (complexLine C σ L)).H' q ⊤ where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' a x := by
    change H'map (baseAct (baseHom (complexFibreMap C σ)) (complexLine C σ L) a) q ⊤ x =
      H'map (complexFibreAlgebraicLineSheafScalar C σ L a) q ⊤ x
    rw [arakelovBaseAct_eq_scalar]

theorem arakelovHR_finrank_eq (q : ℕ) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) q) =
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' q ⊤) :=
  (arakelovHRLinearEquiv C σ L q).finrank_eq

end General

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovGagaPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

/-- **GAGA in degree one for `O`** (the map form): the actual algebraic-to-analytic map
`H¹(X_σ, O) → H¹(X_σ^an, O)` is bijective. -/
def ArakelovGagaH1Unit : Prop :=
  Function.Bijective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) 1)

/-- The map form of GAGA in degree one gives the rank form used by the genus comparison. -/
theorem arakelovGagaH1UnitFinrank_of_bijective (hG : ArakelovGagaH1Unit C σ hSmooth) :
    ArakelovGagaH1UnitFinrank C σ hSmooth := by
  unfold ArakelovGagaH1UnitFinrank
  rw [arakelovHR_finrank_eq]
  let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C₀ σ O hSmooth 1
  have hf : Function.Bijective f := hG
  exact (LinearEquiv.ofBijective f hf).finrank_eq.trans
    (complexFibreLineDolbeaultH1LinearEquivSheafH1 C₀ σ hSmooth O
      (complexFibreUnitLine_locallyRankOne C₀)).symm.finrank_eq

/-- **Half of H⁰-GAGA for `ω`** (proved): `h⁰_alg(ω) ≤ h⁰_∂̄(ω)`. -/
theorem arakelovOmegaH0_finrank_le :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) ≤
      Module.finrank ℂ ((complexFibreLineDolbeaultComplex C₀ σ hSmooth (omegaAdj C)).homology 0) := by
  have hL := omegaAdj_locallyRankOne C
  let P := complexFibreFiniteFramePartition C₀ σ hSmooth (omegaAdj C) hL
  let A := complexFibreSmoothAreaDensityOfPartition C₀ σ hSmooth (omegaAdj C) P
  let H := complexFibreSmoothLineCoefficientMetric C₀ σ hSmooth (omegaAdj C) hL
  letI := complexFibreLineDolbeaultH0_finiteDimensional C₀ σ hSmooth (omegaAdj C) P A H
  rw [arakelovHR_finrank_eq, (complexFibreLineDolbeaultH0LinearEquivSheafH0 C₀ σ hSmooth
    (omegaAdj C)).finrank_eq]
  letI := complexFibreHolomorphicLineSheafH0_finiteDimensional C₀ σ hSmooth (omegaAdj C) P A H
  exact LinearMap.finrank_le_finrank_of_injective
    (f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C₀ σ (omegaAdj C) hSmooth 0)
    (complexFibreGlobalAlgebraicAnalyticH0Map_injective C₀ σ hSmooth (omegaAdj C) hL)

/-- **Named Prop (NOT proved; research-scale): algebraic Serre duality on `X_σ`, rank form.**
`h¹_alg(X_σ, O) = h⁰_alg(X_σ, ω)` with `ω = omegaAdj`. -/
def ArakelovAlgebraicSerreDualityRank : Prop :=
  Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0)

/-- **Named Prop (NOT proved; research-scale): every holomorphic one-form is algebraic**,
rank form `h⁰_∂̄(ω) ≤ h⁰_alg(ω)`. -/
def ArakelovOmegaH0AlgebraicRank : Prop :=
  Module.finrank ℂ ((complexFibreLineDolbeaultComplex C₀ σ hSmooth (omegaAdj C)).homology 0) ≤
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0)

/-- **Named Prop (NOT proved; infrastructure): the analytic line of `ω` is `Ω¹`**, rank form
`h⁰_∂̄(ω) = dim` of the unit-corrected holomorphic one-forms. -/
def ArakelovOmegaDolbeaultH0Forms : Prop :=
  Module.finrank ℂ ((complexFibreLineDolbeaultComplex C₀ σ hSmooth (omegaAdj C)).homology 0) =
    complexFibreAnalyticGenus C₀ σ hSmooth

/-- **`ArakelovGagaH1UnitFinrank` by the dimension route** (conditional on the named Props
`ArakelovAlgebraicSerreDualityRank`, `ArakelovOmegaH0AlgebraicRank`,
`ArakelovOmegaDolbeaultH0Forms`). -/
theorem arakelovGagaH1UnitFinrank_of_serre (hS : ArakelovAlgebraicSerreDualityRank C σ)
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) (hF : ArakelovOmegaDolbeaultH0Forms C σ hSmooth) :
    ArakelovGagaH1UnitFinrank C σ hSmooth := by
  unfold ArakelovGagaH1UnitFinrank
  rw [arakelovDolbeaultH1_finrank_eq_genus C σ hSmooth, hS, ← hF]
  exact le_antisymm (arakelovOmegaH0_finrank_le C σ hSmooth) hA

end ArithCoh.Faltings.RiemannRochConstruction
