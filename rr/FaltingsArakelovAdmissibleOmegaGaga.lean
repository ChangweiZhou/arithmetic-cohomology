import FaltingsArakelovAdmissibleOmegaGenus
import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars
import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticH0
import RequestProject.Archimedean.ComplexFibreFiniteHolomorphicH0
import RequestProject.Archimedean.ComplexFibreSmoothLineMetric
import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import FaltingsArakelovAdmissibleOmegaFrameChart
import FaltingsRRActualGlobalIso
import FaltingsRRActualGlobalFrameTransport
import FaltingsRiemannRochBaseChange
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.DRR.Divisor.PositiveTwistCocycleCore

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
  `h¹_alg(O) = h⁰_alg(ω) = h⁰_an(ω) = g_an = h¹_∂̄(O)`;
* `arakelovOmegaDolbeaultH0Forms_holds` (**formerly a named Prop, now proved**):
  `h⁰_∂̄(ω) = g_an`, i.e. the analytic line of `ω = omegaAdj` is the holomorphic cotangent line
  (section `DolbeaultForms` below);
* `arakelovGagaH1UnitFinrank_of_serre_algebraic`: `ArakelovGagaH1UnitFinrank` from the two
  remaining Props;
* `arakelovHR1Unit_finite`: `H¹_alg(X_σ, O)` is finite-dimensional;
* `arakelovGagaH1UnitFinrank_of_serre_surjective`, `arakelovOmegaH0AlgebraicRank_of_serre_surjective`:
  the alternative reduction with `ArakelovGagaH1UnitSurjective` in place of
  `ArakelovOmegaH0AlgebraicRank`.

## What remains (named Props, NOT proved)

* `ArakelovAlgebraicSerreDualityRank` (research-scale relative to the tree): algebraic Serre
  duality on `X_σ` in rank form, `h¹_alg(O) = h⁰_alg(ω)`. The tree has no duality for curves
  over a field: `RequestProject/PNSerreDuality` is duality on `ℙᴺ` (Laurent/Čech models),
  `RequestProject/SerreLambda` is the determinant-line map `SERRE_lambda`, `M5GagaRR.CurveRRData`
  and `GagaSerreDualityBridge` take duality as an input. The relative LCI form (row A06) is owned
  by the Deligne session; its base change to `ℂ` would give this Prop.
* `ArakelovOmegaH0AlgebraicRank` (research-scale, the GAGA direction): `h⁰_∂̄(ω) ≤ h⁰_alg(ω)`,
  every holomorphic one-form is algebraic. The other inequality is proved.

Route analysis for `ArakelovOmegaH0AlgebraicRank` (none of the candidates closes it in the tree):
* H⁰-injectivity + analytic upper bound + algebraic lower bound: the upper bound `h⁰_∂̄(ω) = g_an`
  is now proved; the needed lower bound `h⁰_alg(ω) ≥ g_an` is, given Serre duality,
  `h¹_alg(O) ≥ g_an = h¹_∂̄(O)`, i.e. the `H¹` comparison itself, so this route is circular unless
  that lower bound comes from elsewhere. The theta genus equality
  (`complexFibreAnalyticGenus_eq_theta_genus`) is analytic-only and gives no algebraic bound.
* Mittag-Leffler (MDol, `ComplexFibreMittagLeffler*`): gives Dolbeault solvability and
  base-point-freeness, all analytic. The non-circular use is through principal parts: `H¹_∂̄(O)` is
  a quotient of the (finite, local, hence algebraic) principal parts `PP`, and the algebraic
  connecting map `PP → H¹_alg(O)` composed with the comparison is the analytic one. That gives
  `ArakelovGagaH1UnitSurjective`, which with Serre duality gives both `ArakelovGagaH1UnitFinrank`
  and `ArakelovOmegaH0AlgebraicRank` (proved below). Missing: (i) surjectivity of
  `PP → H¹_∂̄(O)` (analytic Mittag-Leffler, MDol's target); (ii) the algebraic connecting map for
  `0 → O → O(D) → O(D)/O → 0` and its naturality under
  `complexFibreGlobalAlgebraicAnalyticCohomologyMap` (infrastructure).
* Čech comparison on an affine cover: needs either Leray for the analytic sheaf on algebraic
  affine opens (Behnke–Stein) or "meromorphic functions on `X_σ^an` are rational"; both are
  research-scale here.
Chosen route for future work: the principal-parts/Mittag-Leffler route, because its analytic
half is the one MDol is building and its algebraic half is cohomological infrastructure, with no
analytic-to-algebraic existence theorem needed.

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

/-- **Named Prop (proved below as `arakelovOmegaDolbeaultH0Forms_holds`): the analytic line of
`ω` is `Ω¹`**, rank form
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


/-! ## `ArakelovOmegaDolbeaultH0Forms` is proved: the analytic line of `ω` is `Ω¹`

Route. Carry the Kähler frames `dz_c` (`cotangentFrame`) to `ω = omegaAdj` along the global
`omegaAdjKaehlerIso`; this gives the special `ω`-frame charts `κ c` (center `c`, frame domain
`cotangentFrameDom c`). Their coefficient transitions are the chart derivatives
(`arakelovOmegaCotangentCoefficient_eq_deriv`, from `arakelovFrameCoord_eq_deriv` and
`arakelovPrincipalEval_coordinate`). Holomorphic sections of `ω` on the full `ω`-atlas are then
glued to one-forms on the full unit atlas through the `κ p` at each point
(`arakelovOmegaToForm`), and conversely one-forms are read in each `ω`-frame through the
coefficient `g_{i,κ p}` (`arakelovFormToOmega`). Both maps are injective, both spaces are
finite-dimensional, so `h⁰_∂̄(ω) = g_an`.
-/

section DolbeaultForms
open Filter Set ArithCoh.Archimedean.AffineSchemePoint ArithCoh.Jorgenson.DeligneDualLine
  ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology

local instance arakelovDolbFormsSectionAlgebra
    (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens) :
    Algebra ℂ Γ(complexFibre C.toProjectiveFlatRelativeCurve σ, W) :=
  affineSectionAlgebra (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W

local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

/-- The Kähler frame `dz_c` carried to `ω = omegaAdj` by the global `omegaAdjKaehlerIso`. -/
def arakelovOmegaCotangentFrame (c : Pt) :
    ModuleTrivialOn (complexLine C₀ σ (omegaAdj C)) (cotangentFrameDom C₀ σ hSmooth c) :=
  transportFrame (omegaAdjKaehlerIso C σ hSmooth) (cotangentFrame C₀ σ hSmooth c)

/-- The `c`-frame coordinate of `dz_x(q)` is the evaluated Kähler transition. -/
theorem arakelovKaehlerTransition_eq_frameCoord (c x q : Pt)
    (hc : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c)
    (hx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x) :
    evaluatedLineTransition (complexFibreMap C₀ σ) (cotangentFrame C₀ σ hSmooth c)
        (cotangentFrame C₀ σ hSmooth x) _ inf_le_left inf_le_right
        (complexRationalPointLift C₀ σ _ q ⟨hc, hx⟩) =
      arakelovFrameCoordAt C σ hSmooth c q hc (arakelovFramePoint C σ hSmooth x q hx) := by
  set W := cotangentFrameDom C₀ σ hSmooth c ⊓ cotangentFrameDom C₀ σ hSmooth x
  have hqW : q.val default ∈ W := ⟨hc, hx⟩
  have hrW : Set.range q.val ⊆ (W : Set (complexFibre C₀ σ)) := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t default]
    exact hqW
  have hQv : (complexRationalPointLift C₀ σ W q hqW).val ≫ W.ι = q.val :=
    congrArg Subtype.val (complexRationalPointLift_inclusion C₀ σ W q hqW)
  unfold arakelovFrameCoordAt arakelovFramePoint
  rw [arakelovPointCoordinates_section (complexFibreMap C₀ σ).kaehler q.val _ _ W inf_le_left
      inf_le_right _ _ hrW,
    arakelovActualPointEvaluation_eq (complexFibreMap C₀ σ) W _ q.val hQv hrW]
  unfold evaluatedLineTransition lineTransition
  congr 2
  rw [ModuleTrivialOn.symm_res _ _ W le_rfl inf_le_right (1 : Γ(complexFibre C₀ σ, _))]
  simp only [ArithCoh.Geom.resO, map_one]
  rfl

/-- The `c`-frame coordinate of `dz_x(q)` is the derivative of `z_x ∘ z_c⁻¹` at `z_c(q)`. -/
theorem arakelovFrameCoordAt_eq_chartDeriv (c x q : Pt)
    (hc : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c)
    (hx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x)
    (hqs : q ∈ (arakelovOmegaChart C σ hSmooth c).source) :
    arakelovFrameCoordAt C σ hSmooth c q hc (arakelovFramePoint C σ hSmooth x q hx) =
      deriv (fun w => arakelovOmegaChart C σ hSmooth x ((arakelovOmegaChart C σ hSmooth c).symm w))
        (arakelovOmegaChart C σ hSmooth c q) := by
  let dch := complexFibreChosenChart C₀ σ hSmooth c
  have hqA : q.val default ∈ dch.affineOpen := cotangentFrameDom_le C₀ σ hSmooth c hc
  obtain ⟨a', ha'V, hqa'⟩ := dch.isAffineOpen.exists_basicOpen_le
    (V := cotangentFrameDom C₀ σ hSmooth c ⊓ cotangentFrameDom C₀ σ hSmooth x)
    ⟨q.val default, ⟨hc, hx⟩⟩ hqA
  have hW'c : (complexFibre C₀ σ).basicOpen a' ≤ cotangentFrameDom C₀ σ hSmooth c :=
    ha'V.trans inf_le_left
  have hW'x : (complexFibre C₀ σ).basicOpen a' ≤ cotangentFrameDom C₀ σ hSmooth x :=
    ha'V.trans inf_le_right
  let r' := complexRationalPointLift C₀ σ ((complexFibre C₀ σ).basicOpen a') q hqa'
  obtain ⟨hz', hq'⟩ := arakelovPrincipalChart_mem_target C σ hSmooth c a' r' q hqa' hqs
  rw [arakelovFrameCoord_eq_deriv C σ hSmooth c x a' hW'c hW'x r' hz' q hq' hc hx]
  have hev : (fun w => complexFibrePrincipalChartEvaluationAlgHom C₀ σ hSmooth c
      ((complexFibre C₀ σ).basicOpen a') ((complexFibre C₀ σ).basicOpen_le a') a' rfl r' w
        (affineSectionRestriction (hW'x.trans (cotangentFrameDom_le C₀ σ hSmooth x))
          (complexFibreChosenChart C₀ σ hSmooth x).coordinate)) =ᶠ[𝓝 (arakelovOmegaChart C σ hSmooth c q)]
      fun w => arakelovOmegaChart C σ hSmooth x ((arakelovOmegaChart C σ hSmooth c).symm w) +
        sectionEvaluation (complexFibreMap C₀ σ) (complexFibreChosenChart C₀ σ hSmooth x).center
          (complexFibreChosenChart C₀ σ hSmooth x).coordinate := by
    filter_upwards [(arakelovPrincipalChart C σ hSmooth c a' r').open_target.mem_nhds hz']
      with w hw
    exact arakelovPrincipalEval_coordinate C σ hSmooth c x a' hW'x r' hw
  rw [hev.deriv_eq, deriv_add_const]

/-- **The transported cotangent frames have the chart derivative as transition.** -/
theorem arakelovOmegaCotangentTransition_eq_deriv (c x q : Pt)
    (hc : q.val default ∈ cotangentFrameDom C₀ σ hSmooth c)
    (hx : q.val default ∈ cotangentFrameDom C₀ σ hSmooth x)
    (hqs : q ∈ (arakelovOmegaChart C σ hSmooth c).source) :
    complexLineTransitionAt C₀ σ (arakelovOmegaCotangentFrame C σ hSmooth c)
        (arakelovOmegaCotangentFrame C σ hSmooth x) q hc hx =
      deriv (fun w => arakelovOmegaChart C σ hSmooth x ((arakelovOmegaChart C σ hSmooth c).symm w))
        (arakelovOmegaChart C σ hSmooth c q) := by
  unfold arakelovOmegaCotangentFrame
  rw [complexLineTransitionAt_transportFrame, arakelovKaehlerTransition_eq_frameCoord C σ hSmooth c x q hc hx,
    arakelovFrameCoordAt_eq_chartDeriv C σ hSmooth c x q hc hx hqs]


/-! ### Generic chart calculus -/

section GenericCharts
variable {M : Type} [TopologicalSpace M]

theorem arakelovChart_deriv_chain (φ ψ χ : OpenPartialHomeomorph M ℂ)
    (h1 : AnalyticOnNhd ℂ (φ.symm.trans ψ) (φ.symm.trans ψ).source)
    (h2 : AnalyticOnNhd ℂ (ψ.symm.trans χ) (ψ.symm.trans χ).source) {z : ℂ}
    (hψ : z ∈ (φ.symm.trans ψ).source) (hχ : z ∈ (φ.symm.trans χ).source) :
    deriv (φ.symm.trans χ) z =
      deriv (ψ.symm.trans χ) ((φ.symm.trans ψ) z) * deriv (φ.symm.trans ψ) z := by
  have hpψ : φ.symm z ∈ ψ.source := hψ.2
  have hpχ : φ.symm z ∈ χ.source := hχ.2
  have hjk : (φ.symm.trans ψ) z ∈ (ψ.symm.trans χ).source := by
    refine ⟨ψ.map_source hpψ, ?_⟩
    change ψ.symm (ψ (φ.symm z)) ∈ χ.source
    rw [ψ.left_inv hpψ]
    exact hpχ
  have hmem : ∀ᶠ w in 𝓝 z, w ∈ (φ.symm.trans ψ).source ∩ (φ.symm.trans χ).source :=
    ((φ.symm.trans ψ).open_source.inter (φ.symm.trans χ).open_source).mem_nhds ⟨hψ, hχ⟩
  have heq : ((φ.symm.trans χ) : ℂ → ℂ) =ᶠ[𝓝 z] ((ψ.symm.trans χ) ∘ (φ.symm.trans ψ)) := by
    filter_upwards [hmem] with w hw
    have hpw : φ.symm w ∈ ψ.source := hw.1.2
    change χ (φ.symm w) = χ (ψ.symm (ψ (φ.symm w)))
    rw [ψ.left_inv hpw]
  have hd := ((h2 _ hjk).differentiableAt.hasDerivAt).comp z ((h1 z hψ).differentiableAt.hasDerivAt)
  exact (hd.congr_of_eventuallyEq heq).deriv

/-- Two charts with the same coordinate function have identity transition near any overlap
point. -/
theorem arakelovChart_trans_eventuallyEq_id (φ ψ : OpenPartialHomeomorph M ℂ)
    (hf : ∀ p, φ p = ψ p) {z : ℂ} (hz : z ∈ (φ.symm.trans ψ).source) :
    ((φ.symm.trans ψ) : ℂ → ℂ) =ᶠ[𝓝 z] id := by
  filter_upwards [φ.open_target.mem_nhds hz.1] with w hw
  change ψ (φ.symm w) = w
  rw [← hf]
  exact φ.right_inv hw

theorem arakelovChart_trans_apply_same (φ ψ : OpenPartialHomeomorph M ℂ)
    (hf : ∀ p, φ p = ψ p) {z : ℂ} (hz : z ∈ (φ.symm.trans ψ).source) :
    (φ.symm.trans ψ) z = z :=
  (arakelovChart_trans_eventuallyEq_id φ ψ hf hz).eq_of_nhds

theorem arakelovChart_trans_deriv_same (φ ψ : OpenPartialHomeomorph M ℂ)
    (hf : ∀ p, φ p = ψ p) {z : ℂ} (hz : z ∈ (φ.symm.trans ψ).source) :
    deriv (φ.symm.trans ψ) z = 1 := by
  rw [(arakelovChart_trans_eventuallyEq_id φ ψ hf hz).deriv_eq, deriv_id]

end GenericCharts

/-! ### Mixed frame charts -/

theorem arakelovFrameChart_mixed_analyticOnNhd {L L' : C.toProjectiveFlatRelativeCurve.X.Modules}
    (i : ComplexFibreLineFrameChartIndex C₀ σ L) (j : ComplexFibreLineFrameChartIndex C₀ σ L') :
    AnalyticOnNhd ℂ ((complexFibreLineFrameChart C₀ σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C₀ σ hSmooth L' j))
      ((complexFibreLineFrameChart C₀ σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C₀ σ hSmooth L' j)).source :=
  (complexFibreGlobalChartAt_transition_analyticOnNhd C₀ σ hSmooth i.center j.center).mono
    (fun _ hz => ⟨hz.1.1, hz.2.1⟩)

/-- The special `ω`-index of the transported cotangent frame at `c`. -/
def arakelovOmegaCotangentIndex (c : Pt) : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C) where
  center := c
  frameOpen := cotangentFrameDom C₀ σ hSmooth c
  frame := arakelovOmegaCotangentFrame C σ hSmooth c
  center_mem := cotangentFrameDom_mem C₀ σ hSmooth c

local notation "κ" => arakelovOmegaCotangentIndex C σ hSmooth
local notation "υ" => complexFibreCanonicalUnitFrameChart C₀ σ
local notation "φω" => complexFibreLineFrameChart C₀ σ hSmooth (omegaAdj C)
local notation "φO" => complexFibreLineFrameChart C₀ σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
local notation "gω" => complexFibreLineFrameCoefficient C₀ σ hSmooth (omegaAdj C)

/-- **The `ω`-frame coefficient between transported cotangent frames is the chart derivative.** -/
theorem arakelovOmegaCotangentCoefficient_eq_deriv (c x : Pt) {w : ℂ}
    (hw : w ∈ ((φω (κ c)).symm.trans (φω (κ x))).source) :
    gω (κ c) (κ x) w = deriv ((φω (κ c)).symm.trans (φω (κ x))) w := by
  rw [complexFibreLineFrameCoefficient_eq_at C₀ σ hSmooth (omegaAdj C) (κ c) (κ x) w hw]
  have hqs : (φω (κ c)).symm w ∈ (arakelovOmegaChart C σ hSmooth c).source :=
    ⟨((φω (κ c)).map_target hw.1).1, trivial⟩
  have h := arakelovOmegaCotangentTransition_eq_deriv C σ hSmooth c x ((φω (κ c)).symm w)
    (hw.1.2) hw.2.2 hqs
  refine h.trans ?_
  have hz : arakelovOmegaChart C σ hSmooth c ((φω (κ c)).symm w) = w := (φω (κ c)).right_inv hw.1
  rw [hz]
  rfl


/-! ### From holomorphic sections of `ω` to holomorphic one-forms -/

local notation "Hω" => complexFibreHolomorphicLineZeroSubmodule C₀ σ hSmooth (omegaAdj C)
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C₀ σ hSmooth

open scoped Classical in
/-- Zero extension of a target-valued coefficient family. -/
def arakelovOmegaExt (u : ComplexFibreLineTargetScalarFamily C₀ σ hSmooth (omegaAdj C))
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) (z : ℂ) : ℂ :=
  if h : z ∈ (φω i).target then u i ⟨z, h⟩ else 0

theorem arakelovOmegaExt_of_mem (u : ComplexFibreLineTargetScalarFamily C₀ σ hSmooth (omegaAdj C))
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) {z : ℂ} (h : z ∈ (φω i).target) :
    arakelovOmegaExt C σ hSmooth u i z = u i ⟨z, h⟩ := by
  unfold arakelovOmegaExt
  rw [dif_pos h]

theorem arakelovOmegaExt_add (u v : ComplexFibreLineTargetScalarFamily C₀ σ hSmooth (omegaAdj C))
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) (z : ℂ) :
    arakelovOmegaExt C σ hSmooth (u + v) i z =
      arakelovOmegaExt C σ hSmooth u i z + arakelovOmegaExt C σ hSmooth v i z := by
  unfold arakelovOmegaExt
  split_ifs
  · rfl
  · simp

theorem arakelovOmegaExt_smul (a : ℂ) (u : ComplexFibreLineTargetScalarFamily C₀ σ hSmooth (omegaAdj C))
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) (z : ℂ) :
    arakelovOmegaExt C σ hSmooth (a • u) i z = a * arakelovOmegaExt C σ hSmooth u i z := by
  unfold arakelovOmegaExt
  split_ifs
  · rfl
  · simp

theorem arakelovOmegaExt_analyticOnNhd (f : Hω) (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) :
    AnalyticOnNhd ℂ (arakelovOmegaExt C σ hSmooth f.val.val i) (φω i).target := by
  obtain ⟨F, hF, hFf⟩ := f.property i
  exact AnalyticOnNhd.congr (φω i).open_target hF
    (fun z hz => (hFf ⟨z, hz⟩).trans (arakelovOmegaExt_of_mem C σ hSmooth _ i hz).symm)

theorem arakelovOmegaExt_descent (f : Hω) (i j : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C))
    {z : ℂ} (hz : z ∈ ((φω i).symm.trans (φω j)).source) :
    arakelovOmegaExt C σ hSmooth f.val.val i z =
      gω i j z * arakelovOmegaExt C σ hSmooth f.val.val j (((φω i).symm.trans (φω j)) z) := by
  have hj : ((φω i).symm.trans (φω j)) z ∈ (φω j).target := (φω j).map_source hz.2
  rw [arakelovOmegaExt_of_mem C σ hSmooth _ i hz.1, arakelovOmegaExt_of_mem C σ hSmooth _ j hj]
  exact f.val.property.2 i j z hz

theorem arakelovOmegaCotangentIndex_mem_source (c : Pt) : c ∈ (φω (κ c)).source :=
  complexFibreLineFrameChart_mem_source C₀ σ hSmooth (omegaAdj C) (κ c)

/-- The one-form coefficient in the frame chart `k`, read through the cotangent frame at `c`. -/
def arakelovOmegaToFormVal (f : Hω)
    (k : ComplexFibreLineFrameChartIndex C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)) (c : Pt) :
    ℂ → ℂ := fun z =>
  arakelovOmegaExt C σ hSmooth f.val.val (κ c) (((φO k).symm.trans (φω (κ c))) z) *
    deriv ((φO k).symm.trans (φω (κ c))) z

theorem arakelovOmegaToFormVal_indep (f : Hω)
    (k : ComplexFibreLineFrameChartIndex C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)) (c c' : Pt)
    {z : ℂ} (hz : z ∈ (φO k).target) (hc : (φO k).symm z ∈ (φω (κ c)).source)
    (hc' : (φO k).symm z ∈ (φω (κ c')).source) :
    arakelovOmegaToFormVal C σ hSmooth f k c z = arakelovOmegaToFormVal C σ hSmooth f k c' z := by
  have h1 : z ∈ ((φO k).symm.trans (φω (κ c))).source := ⟨hz, hc⟩
  have h2 : z ∈ ((φO k).symm.trans (φω (κ c'))).source := ⟨hz, hc'⟩
  have hw : ((φO k).symm.trans (φω (κ c))) z ∈ ((φω (κ c)).symm.trans (φω (κ c'))).source := by
    refine ⟨(φω (κ c)).map_source hc, ?_⟩
    change (φω (κ c)).symm ((φω (κ c)) ((φO k).symm z)) ∈ (φω (κ c')).source
    rw [(φω (κ c)).left_inv hc]
    exact hc'
  have hpt : ((φω (κ c)).symm.trans (φω (κ c'))) (((φO k).symm.trans (φω (κ c))) z) =
      ((φO k).symm.trans (φω (κ c'))) z := by
    change (φω (κ c')) ((φω (κ c)).symm ((φω (κ c)) ((φO k).symm z))) = (φω (κ c')) ((φO k).symm z)
    rw [(φω (κ c)).left_inv hc]
  have hchain := arakelovChart_deriv_chain (φO k) (φω (κ c)) (φω (κ c'))
    (arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth k (κ c))
    (arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth (κ c) (κ c')) h1 h2
  unfold arakelovOmegaToFormVal
  rw [arakelovOmegaExt_descent C σ hSmooth f (κ c) (κ c') hw,
    arakelovOmegaCotangentCoefficient_eq_deriv C σ hSmooth c c' hw, hpt, hchain]
  ring

open scoped Classical in
/-- The glued one-form coefficient. -/
def arakelovOmegaToFormFun (f : Hω)
    (k : ComplexFibreLineFrameChartIndex C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ :=
  if z ∈ (φO k).target then arakelovOmegaToFormVal C σ hSmooth f k ((φO k).symm z) z else 0

theorem arakelovOmegaToFormFun_mem (f : Hω) :
    arakelovOmegaToFormFun C σ hSmooth f ∈
      complexFibreUnitCorrectedHolomorphicOneFormSubmodule C₀ σ hSmooth := by
  refine ⟨fun k z hz => ?_, fun k l z hz => ?_, fun k z hz => by
    simp [arakelovOmegaToFormFun, hz]⟩
  · have hp₀ := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φO k).symm z)
    have hsrc : z ∈ ((φO k).symm.trans (φω (κ ((φO k).symm z)))).source := ⟨hz, hp₀⟩
    have heq : arakelovOmegaToFormVal C σ hSmooth f k ((φO k).symm z) =ᶠ[𝓝 z]
        arakelovOmegaToFormFun C σ hSmooth f k := by
      filter_upwards [((φO k).symm.trans (φω (κ ((φO k).symm z)))).open_source.mem_nhds hsrc]
        with w hw
      have hw1 : w ∈ (φO k).target := hw.1
      rw [arakelovOmegaToFormFun, if_pos hw1]
      exact arakelovOmegaToFormVal_indep C σ hSmooth f k _ _ hw1 hw.2
        (arakelovOmegaCotangentIndex_mem_source C σ hSmooth _)
    refine AnalyticAt.congr ?_ heq
    have hT := arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth k (κ ((φO k).symm z))
    have hmem : ((φO k).symm.trans (φω (κ ((φO k).symm z)))) z ∈
        (φω (κ ((φO k).symm z))).target := (φω (κ ((φO k).symm z))).map_source hp₀
    exact ((arakelovOmegaExt_analyticOnNhd C σ hSmooth f _ _ hmem).comp (hT z hsrc)).mul
      (hT.deriv z hsrc)
  · have hp := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φO k).symm z)
    have hTl : ((φO k).symm.trans (φO l)) z ∈ (φO l).target := (φO l).map_source hz.2
    have hpl : (φO l).symm (((φO k).symm.trans (φO l)) z) = (φO k).symm z := (φO l).left_inv hz.2
    have hz1 : z ∈ (φO k).target := hz.1
    rw [arakelovOmegaToFormFun, if_pos hz1, arakelovOmegaToFormFun, if_pos hTl, hpl]
    have hsrc : z ∈ ((φO k).symm.trans (φω (κ ((φO k).symm z)))).source := ⟨hz1, hp⟩
    have hchain := arakelovChart_deriv_chain (φO k) (φO l) (φω (κ ((φO k).symm z)))
      (arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth k l)
      (arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth l (κ ((φO k).symm z))) hz hsrc
    have hpt : ((φO l).symm.trans (φω (κ ((φO k).symm z)))) (((φO k).symm.trans (φO l)) z) =
        ((φO k).symm.trans (φω (κ ((φO k).symm z)))) z := by
      change (φω (κ ((φO k).symm z))) ((φO l).symm (((φO k).symm.trans (φO l)) z)) =
        (φω (κ ((φO k).symm z))) ((φO k).symm z)
      rw [hpl]
    unfold arakelovOmegaToFormVal
    rw [hpt, hchain]
    ring

/-- **Holomorphic sections of `ω` give holomorphic one-forms.** -/
def arakelovOmegaToForm : Hω →ₗ[ℂ] Forms where
  toFun f := ⟨arakelovOmegaToFormFun C σ hSmooth f, arakelovOmegaToFormFun_mem C σ hSmooth f⟩
  map_add' f g := by
    apply Subtype.ext
    funext k z
    change arakelovOmegaToFormFun C σ hSmooth (f + g) k z =
      arakelovOmegaToFormFun C σ hSmooth f k z + arakelovOmegaToFormFun C σ hSmooth g k z
    unfold arakelovOmegaToFormFun arakelovOmegaToFormVal
    split_ifs
    · rw [show (f + g).val.val = f.val.val + g.val.val from rfl, arakelovOmegaExt_add]
      ring
    · simp
  map_smul' a f := by
    apply Subtype.ext
    funext k z
    change arakelovOmegaToFormFun C σ hSmooth (a • f) k z = a * arakelovOmegaToFormFun C σ hSmooth f k z
    unfold arakelovOmegaToFormFun arakelovOmegaToFormVal
    split_ifs
    · rw [show (a • f).val.val = a • f.val.val from rfl, arakelovOmegaExt_smul]
      ring
    · simp

theorem arakelovOmegaToForm_injective : Function.Injective (arakelovOmegaToForm C σ hSmooth) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  apply Subtype.ext
  funext i zz
  obtain ⟨z, hz⟩ := zz
  change f.val.val i ⟨z, hz⟩ = 0
  have hpi : (φω i).symm z ∈ (φω i).source := (φω i).map_target hz
  have hpκ := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φω i).symm z)
  have hpk : (φω i).symm z ∈ (φO (υ ((φω i).symm z))).source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (υ ((φω i).symm z))
  have hz' := (φO (υ ((φω i).symm z))).map_source hpk
  have h0 : arakelovOmegaToFormFun C σ hSmooth f (υ ((φω i).symm z))
      ((φO (υ ((φω i).symm z))) ((φω i).symm z)) = 0 :=
    congrFun (congrFun (congrArg Subtype.val hf) _) _
  rw [arakelovOmegaToFormFun, if_pos hz', (φO (υ ((φω i).symm z))).left_inv hpk] at h0
  have hsrc : (φO (υ ((φω i).symm z))) ((φω i).symm z) ∈
      ((φO (υ ((φω i).symm z))).symm.trans (φω (κ ((φω i).symm z)))).source := by
    refine ⟨hz', ?_⟩
    change (φO (υ ((φω i).symm z))).symm ((φO (υ ((φω i).symm z))) ((φω i).symm z)) ∈
      (φω (κ ((φω i).symm z))).source
    rw [(φO (υ ((φω i).symm z))).left_inv hpk]
    exact hpκ
  have hf' : ∀ q, (φO (υ ((φω i).symm z))) q = (φω (κ ((φω i).symm z))) q := fun _ => rfl
  unfold arakelovOmegaToFormVal at h0
  rw [arakelovChart_trans_deriv_same _ _ hf' hsrc, mul_one,
    arakelovChart_trans_apply_same _ _ hf' hsrc] at h0
  have hiκ : z ∈ ((φω i).symm.trans (φω (κ ((φω i).symm z)))).source := ⟨hz, hpκ⟩
  have hd := arakelovOmegaExt_descent C σ hSmooth f i _ hiκ
  rw [arakelovOmegaExt_of_mem C σ hSmooth _ i hz] at hd
  rw [hd]
  change _ * arakelovOmegaExt C σ hSmooth f.val.val _
    ((φO (υ ((φω i).symm z))) ((φω i).symm z)) = 0
  rw [h0, mul_zero]


/-! ### From holomorphic one-forms to holomorphic sections of `ω` -/

/-- The `ω`-coefficient in the frame chart `i`, read through the cotangent frame at `c`. -/
def arakelovFormToOmegaVal (η : Forms) (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C))
    (c : Pt) : ℂ → ℂ := fun z =>
  gω i (κ c) z * η.val (υ c) (((φω i).symm.trans (φO (υ c))) z)

theorem arakelovFormToOmegaVal_indep (η : Forms)
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) (c c' : Pt)
    {z : ℂ} (hz : z ∈ (φω i).target) (hc : (φω i).symm z ∈ (φω (κ c)).source)
    (hc' : (φω i).symm z ∈ (φω (κ c')).source) :
    arakelovFormToOmegaVal C σ hSmooth η i c z = arakelovFormToOmegaVal C σ hSmooth η i c' z := by
  have hic : z ∈ ((φω i).symm.trans (φω (κ c))).source := ⟨hz, hc⟩
  have hco := complexFibreLineFrameCoefficient_comp_transport C₀ σ hSmooth (omegaAdj C) i (κ c) (κ c')
    z hic hc'
  have hw : ((φω i).symm.trans (φω (κ c))) z ∈ ((φω (κ c)).symm.trans (φω (κ c'))).source := by
    refine ⟨(φω (κ c)).map_source hc, ?_⟩
    change (φω (κ c)).symm ((φω (κ c)) ((φω i).symm z)) ∈ (φω (κ c')).source
    rw [(φω (κ c)).left_inv hc]
    exact hc'
  have hK := arakelovOmegaCotangentCoefficient_eq_deriv C σ hSmooth c c' hw
  have hpu : (φω i).symm z ∈ (φO (υ c)).source := ⟨hc.1, trivial⟩
  have hpu' : (φω i).symm z ∈ (φO (υ c')).source := ⟨hc'.1, trivial⟩
  have hw' : ((φω i).symm.trans (φO (υ c))) z ∈ ((φO (υ c)).symm.trans (φO (υ c'))).source := by
    refine ⟨(φO (υ c)).map_source hpu, ?_⟩
    change (φO (υ c)).symm ((φO (υ c)) ((φω i).symm z)) ∈ (φO (υ c')).source
    rw [(φO (υ c)).left_inv hpu]
    exact hpu'
  have hlaw := η.property.2.1 (υ c) (υ c') _ hw'
  have hpt : ((φO (υ c)).symm.trans (φO (υ c'))) (((φω i).symm.trans (φO (υ c))) z) =
      ((φω i).symm.trans (φO (υ c'))) z := by
    change (φO (υ c')) ((φO (υ c)).symm ((φO (υ c)) ((φω i).symm z))) =
      (φO (υ c')) ((φω i).symm z)
    rw [(φO (υ c)).left_inv hpu]
  have hfun : (((φω (κ c)).symm.trans (φω (κ c')) : OpenPartialHomeomorph ℂ ℂ) : ℂ → ℂ) =
      (((φO (υ c)).symm.trans (φO (υ c')) : OpenPartialHomeomorph ℂ ℂ) : ℂ → ℂ) := rfl
  have hpt' : ((φω i).symm.trans (φω (κ c))) z = ((φω i).symm.trans (φO (υ c))) z := rfl
  unfold arakelovFormToOmegaVal
  rw [← hco, hK, hfun, hpt', hlaw, hpt]
  ring

/-- The analytic representative of the `ω`-coefficient on the chart `i`. -/
def arakelovFormToOmegaRep (η : Forms) (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) :
    ℂ → ℂ := fun z => arakelovFormToOmegaVal C σ hSmooth η i ((φω i).symm z) z

theorem arakelovFormToOmegaRep_analyticOnNhd (η : Forms)
    (i : ComplexFibreLineFrameChartIndex C₀ σ (omegaAdj C)) :
    AnalyticOnNhd ℂ (arakelovFormToOmegaRep C σ hSmooth η i) (φω i).target := by
  intro z hz
  have hp₀ := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φω i).symm z)
  have hsrc : z ∈ ((φω i).symm.trans (φω (κ ((φω i).symm z)))).source := ⟨hz, hp₀⟩
  have heq : arakelovFormToOmegaVal C σ hSmooth η i ((φω i).symm z) =ᶠ[𝓝 z]
      arakelovFormToOmegaRep C σ hSmooth η i := by
    filter_upwards [((φω i).symm.trans (φω (κ ((φω i).symm z)))).open_source.mem_nhds hsrc]
      with w hw
    have hw1 : w ∈ (φω i).target := hw.1
    exact arakelovFormToOmegaVal_indep C σ hSmooth η i _ _ hw1 hw.2
      (arakelovOmegaCotangentIndex_mem_source C σ hSmooth _)
  refine AnalyticAt.congr ?_ heq
  have hpu : (φω i).symm z ∈ (φO (υ ((φω i).symm z))).source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (υ ((φω i).symm z))
  have hsrcu : z ∈ ((φω i).symm.trans (φO (υ ((φω i).symm z)))).source := ⟨hz, hpu⟩
  have hT := arakelovFrameChart_mixed_analyticOnNhd C σ hSmooth i (υ ((φω i).symm z))
  have hmem : ((φω i).symm.trans (φO (υ ((φω i).symm z)))) z ∈ (φO (υ ((φω i).symm z))).target :=
    (φO (υ ((φω i).symm z))).map_source hpu
  have hg := complexFibreLineFrameCoefficient_analyticOnNhd C₀ σ hSmooth (omegaAdj C) i
    (κ ((φω i).symm z)) z hsrc
  exact hg.mul ((η.property.1 _ _ hmem).comp (hT z hsrcu))

/-- The target-valued `ω`-coefficient family of a one-form. -/
def arakelovFormToOmegaFun (η : Forms) :
    ComplexFibreLineTargetScalarFamily C₀ σ hSmooth (omegaAdj C) := fun i z =>
  arakelovFormToOmegaRep C σ hSmooth η i z.val

theorem arakelovFormToOmegaFun_smooth (η : Forms) :
    arakelovFormToOmegaFun C σ hSmooth η ∈
      complexFibreSmoothLineZeroSubmodule C₀ σ hSmooth (omegaAdj C) := by
  refine ⟨fun i => ⟨arakelovFormToOmegaRep C σ hSmooth η i,
    ((arakelovFormToOmegaRep_analyticOnNhd C σ hSmooth η i).contDiffOn
      (φω i).open_target.uniqueDiffOn).restrict_scalars ℝ,
    fun _ => rfl⟩, fun i j z hz => ?_⟩
  change arakelovFormToOmegaVal C σ hSmooth η i ((φω i).symm z) z =
    gω i j z * arakelovFormToOmegaVal C σ hSmooth η j
      ((φω j).symm (((φω i).symm.trans (φω j)) z)) (((φω i).symm.trans (φω j)) z)
  have hpj : (φω j).symm (((φω i).symm.trans (φω j)) z) = (φω i).symm z := (φω j).left_inv hz.2
  rw [hpj]
  have hp := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φω i).symm z)
  have hco := complexFibreLineFrameCoefficient_comp_transport C₀ σ hSmooth (omegaAdj C) i j
    (κ ((φω i).symm z)) z hz hp
  have hpt : ((φω j).symm.trans (φO (υ ((φω i).symm z)))) (((φω i).symm.trans (φω j)) z) =
      ((φω i).symm.trans (φO (υ ((φω i).symm z)))) z := by
    change (φO (υ ((φω i).symm z))) ((φω j).symm (((φω i).symm.trans (φω j)) z)) =
      (φO (υ ((φω i).symm z))) ((φω i).symm z)
    rw [hpj]
  unfold arakelovFormToOmegaVal
  rw [hpt, ← hco]
  ring

theorem arakelovFormToOmegaFun_holomorphic (η : Forms) :
    (⟨arakelovFormToOmegaFun C σ hSmooth η, arakelovFormToOmegaFun_smooth C σ hSmooth η⟩ :
      complexFibreSmoothLineZeroSubmodule C₀ σ hSmooth (omegaAdj C)) ∈ Hω :=
  fun i => ⟨arakelovFormToOmegaRep C σ hSmooth η i,
    arakelovFormToOmegaRep_analyticOnNhd C σ hSmooth η i, fun _ => rfl⟩

/-- **Holomorphic one-forms give holomorphic sections of `ω`.** -/
def arakelovFormToOmega : Forms →ₗ[ℂ] Hω where
  toFun η := ⟨⟨arakelovFormToOmegaFun C σ hSmooth η, arakelovFormToOmegaFun_smooth C σ hSmooth η⟩,
    arakelovFormToOmegaFun_holomorphic C σ hSmooth η⟩
  map_add' η ψ := by
    apply Subtype.ext
    apply Subtype.ext
    funext i z
    exact mul_add _ _ _
  map_smul' a η := by
    apply Subtype.ext
    apply Subtype.ext
    funext i z
    exact mul_left_comm _ _ _

theorem arakelovFormToOmega_injective : Function.Injective (arakelovFormToOmega C σ hSmooth) := by
  rw [injective_iff_map_eq_zero]
  intro η hη
  apply Subtype.ext
  funext k z
  change η.val k z = 0
  by_cases hz : z ∈ (φO k).target
  · have hpk : (φO k).symm z ∈ (φO k).source := (φO k).map_target hz
    have hpκ := arakelovOmegaCotangentIndex_mem_source C σ hSmooth ((φO k).symm z)
    have hpu : (φO k).symm z ∈ (φO (υ ((φO k).symm z))).source :=
      complexFibreLineFrameChart_mem_source C₀ σ hSmooth _ (υ ((φO k).symm z))
    have hz'' : (φω (κ ((φO k).symm z))) ((φO k).symm z) ∈ (φω (κ ((φO k).symm z))).target :=
      (φω (κ ((φO k).symm z))).map_source hpκ
    have h0 : arakelovFormToOmegaVal C σ hSmooth η (κ ((φO k).symm z))
        ((φω (κ ((φO k).symm z))).symm ((φω (κ ((φO k).symm z))) ((φO k).symm z)))
        ((φω (κ ((φO k).symm z))) ((φO k).symm z)) = 0 :=
      congrFun (congrFun (congrArg (fun t => t.val.val) hη) (κ ((φO k).symm z)))
        ⟨_, hz''⟩
    rw [(φω (κ ((φO k).symm z))).left_inv hpκ] at h0
    unfold arakelovFormToOmegaVal at h0
    rw [complexFibreLineFrameCoefficient_self C₀ σ hSmooth (omegaAdj C) _ _ hz'', one_mul] at h0
    have hzs : z ∈ ((φO k).symm.trans (φO (υ ((φO k).symm z)))).source := ⟨hz, hpu⟩
    rw [η.property.2.1 k _ z hzs]
    change η.val (υ ((φO k).symm z)) ((φO (υ ((φO k).symm z))) ((φO k).symm z)) * _ = 0
    have h0' : η.val (υ ((φO k).symm z)) ((φO (υ ((φO k).symm z))) ((φO k).symm z)) = 0 := by
      refine Eq.trans ?_ h0
      change η.val (υ ((φO k).symm z)) ((φO (υ ((φO k).symm z))) ((φO k).symm z)) =
        η.val (υ ((φO k).symm z)) ((φO (υ ((φO k).symm z)))
          ((φω (κ ((φO k).symm z))).symm ((φω (κ ((φO k).symm z))) ((φO k).symm z))))
      rw [(φω (κ ((φO k).symm z))).left_inv hpκ]
    rw [h0', zero_mul]
  · exact η.property.2.2 k z hz

/-! ### The dimension identity -/

theorem arakelovOmegaHolomorphic_finrank_eq_genus :
    Module.finrank ℂ Hω = complexFibreAnalyticGenus C₀ σ hSmooth := by
  have hL := omegaAdj_locallyRankOne C
  let P := complexFibreFiniteFramePartition C₀ σ hSmooth (omegaAdj C) hL
  let A := complexFibreSmoothAreaDensityOfPartition C₀ σ hSmooth (omegaAdj C) P
  let H := complexFibreSmoothLineCoefficientMetric C₀ σ hSmooth (omegaAdj C) hL
  letI := complexFibreLineDolbeaultH0_finiteDimensional C₀ σ hSmooth (omegaAdj C) P A H
  letI : FiniteDimensional ℂ Hω :=
    (complexFibreLineDolbeaultH0IsoHolomorphic C₀ σ hSmooth (omegaAdj C)).toLinearEquiv.finiteDimensional
  unfold complexFibreAnalyticGenus
  exact le_antisymm
    (LinearMap.finrank_le_finrank_of_injective (arakelovOmegaToForm_injective C σ hSmooth))
    (LinearMap.finrank_le_finrank_of_injective (arakelovFormToOmega_injective C σ hSmooth))

/-- **`ArakelovOmegaDolbeaultH0Forms` holds.** -/
theorem arakelovOmegaDolbeaultH0Forms_holds : ArakelovOmegaDolbeaultH0Forms C σ hSmooth := by
  unfold ArakelovOmegaDolbeaultH0Forms
  rw [(complexFibreLineDolbeaultH0IsoHolomorphic C₀ σ hSmooth (omegaAdj C)).toLinearEquiv.finrank_eq]
  exact arakelovOmegaHolomorphic_finrank_eq_genus C σ hSmooth


/-! ### Consequences for GAGA in degree one -/

/-- `ArakelovGagaH1UnitFinrank` from algebraic Serre duality and algebraicity of holomorphic
one-forms (the third input is now proved). -/
theorem arakelovGagaH1UnitFinrank_of_serre_algebraic (hS : ArakelovAlgebraicSerreDualityRank C σ)
    (hA : ArakelovOmegaH0AlgebraicRank C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth :=
  arakelovGagaH1UnitFinrank_of_serre C σ hSmooth hS hA (arakelovOmegaDolbeaultH0Forms_holds C σ hSmooth)

/-- The algebraic `H¹(X_σ, O)` is finite-dimensional (flat base change of the arithmetic `H¹`,
which is a finite `𝓞_K`-module). -/
theorem arakelovHR1Unit_finite :
    Module.Finite ℂ (HR (baseHom (complexFibreMap C₀ σ))
      (complexLine C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)) 1) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  haveI := ArithCoh.ProjectiveFiniteness.arithmeticCurve_H1_finite C₀
    (SheafOfModules.unit C.X.ringCatSheaf) (fun _ => ⟨⊤, trivial, ⟨ArithCoh.DRR.Divisor.unitFrame ⊤⟩⟩)
  exact Module.Finite.equiv (arithmeticPointH1 C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreUnitLine_locallyRankOne C₀))

/-- **Named Prop (NOT proved): surjectivity of the actual comparison map on `H¹(O)`**
(the Mittag-Leffler half of GAGA in degree one). -/
def ArakelovGagaH1UnitSurjective : Prop :=
  Function.Surjective (complexFibreGlobalAlgebraicAnalyticCohomologyMap C₀ σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) 1)

/-- `ArakelovGagaH1UnitFinrank` from algebraic Serre duality and surjectivity of the `H¹` map. -/
theorem arakelovGagaH1UnitFinrank_of_serre_surjective (hS : ArakelovAlgebraicSerreDualityRank C σ)
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovGagaH1UnitFinrank C σ hSmooth := by
  unfold ArakelovGagaH1UnitFinrank
  apply le_antisymm
  · rw [hS, arakelovDolbeaultH1_finrank_eq_genus C σ hSmooth,
      ← arakelovOmegaDolbeaultH0Forms_holds C σ hSmooth]
    exact arakelovOmegaH0_finrank_le C σ hSmooth
  · haveI := arakelovHR1Unit_finite C σ
    haveI : Module.Finite ℂ ((modAb (complexLine C₀ σ (SheafOfModules.unit C.X.ringCatSheaf))).H' 1 ⊤) :=
      Module.Finite.equiv (arakelovHRLinearEquiv C₀ σ (SheafOfModules.unit C.X.ringCatSheaf) 1)
    rw [arakelovHR_finrank_eq, (complexFibreLineDolbeaultH1LinearEquivSheafH1 C₀ σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreUnitLine_locallyRankOne C₀)).finrank_eq]
    let f := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap C₀ σ
      (SheafOfModules.unit C.X.ringCatSheaf) hSmooth 1
    have hf : Function.Surjective f := hG
    have h := LinearMap.finrank_range_le f
    rwa [LinearMap.range_eq_top.mpr hf, finrank_top] at h

/-- Algebraicity of holomorphic one-forms follows from Serre duality and `H¹` surjectivity. -/
theorem arakelovOmegaH0AlgebraicRank_of_serre_surjective (hS : ArakelovAlgebraicSerreDualityRank C σ)
    (hG : ArakelovGagaH1UnitSurjective C σ hSmooth) : ArakelovOmegaH0AlgebraicRank C σ hSmooth := by
  unfold ArakelovOmegaH0AlgebraicRank
  have h := arakelovGagaH1UnitFinrank_of_serre_surjective C σ hSmooth hS hG
  unfold ArakelovGagaH1UnitFinrank at h
  rw [arakelovOmegaDolbeaultH0Forms_holds C σ hSmooth, ← arakelovDolbeaultH1_finrank_eq_genus C σ hSmooth,
    ← h, hS]

end DolbeaultForms

end ArithCoh.Faltings.RiemannRochConstruction
