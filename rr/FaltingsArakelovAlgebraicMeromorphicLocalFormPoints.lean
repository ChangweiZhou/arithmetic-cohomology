import FaltingsArakelovAlgebraicMeromorphicLocalForm
import FaltingsArakelovPrincipalNormFormula
import FaltingsPrimeHorizontalOrderedKernelIso
import RequestProject.Archimedean.ComplexFibrePrincipalGreenChartBridge
import RequestProject.Archimedean.ComplexFibreCartierEquationSimpleZero
import RequestProject.Archimedean.SectionPointEvaluationIdeal

/-! # M5b-close, part 7: the local form of `log |f|_w` at the points of `div f`

Canonical chart `Φ_y = arakelovGreenPoleChart y`, `z₀ = Φ_y(y)`.

* `arakelovValue_eq_chartCoefficient`: the value at `q` of the germ of a regular function `b` on
  `U ⊆ C.X` is the chart coefficient of `ι^* b` at `Φ_y(q)`.
* `arakelovUniformizer_chartCoefficient_simpleZero`: if the pull-back of `π ∈ Γ(U, O)` generates
  the point ideal of `y` on some affine open of `X_σ`, its chart coefficient is holomorphic at
  `z₀`, vanishes there and has nonzero derivative (`complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal`
  through the principal/Green chart bridge).
* `arakelovPrincipalComplexDivisor_apply_of_mem`: `(div f)_{w,y} = ord_q f` for `y ∈ q_w`.
* `arakelovStalk_uniformizer_factor`: at a codimension-one point, `f = u · ϖⁿ` with `ϖ` a
  uniformizer, `u` a unit and `n = ord f`.
* **`ArakelovComplexPointUniformizer`** (named algebraic Prop): at a complex point `y` whose
  centre has a nonzero principal maximal ideal `(π)`, the pull-back of `π` generates the point
  ideal of `y` on some affine open of `X_σ` (`X_σ → X` is unramified at `y`: the residue field of
  the centre is separable over `K`).
* **`arakelovPrincipalLogAbs_localForm_at`**, `arakelovPrincipalLogAbsLocalFormAtPoints_holds`,
  `arakelovPrincipalLogAbsCurrent_holds` and **`arakelovPrincipal_pair_eq_zero`** (M5b with the
  in-support balance `hS` and `ArakelovComplexPointUniformizer` as the only inputs).

Private names of other modules used: `primeHorizontalOrderedPoints_nodup`
(`FaltingsPrimeHorizontalOrderedKernelIso`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical Topology

local macro "orderedNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)

namespace ArithCoh.Faltings.RR

/-! ### Chart coefficients of pulled-back regular functions -/

section Chart
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLFPTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The chart coefficient at `Φ_y` of the pull-back of `b ∈ Γ(U, O)`. -/
abbrev arakelovPullbackChartCoefficient (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (b : Γ(C.X, U)) : ℂ → ℂ :=
  arakelovStructureSectionChartCoefficient C σ hSmooth y (complexFibreι C σ ⁻¹ᵁ U)
    ((complexFibreι C σ).appLE U (complexFibreι C σ ⁻¹ᵁ U) le_rfl b)

/-- The chart domain of `arakelovPullbackChartCoefficient`. -/
abbrev arakelovPullbackChartDomain (y : ComplexRationalPoint C σ) (U : C.X.Opens) : Set ℂ :=
  (complexFibreOpenLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreAlgebraicOpenPreimage C σ (complexFibreι C σ ⁻¹ᵁ U))
    (complexFibreCanonicalUnitFrameChart C σ y)).target

theorem arakelovPullbackChartDomain_eq (y : ComplexRationalPoint C σ) (U : C.X.Opens) :
    arakelovPullbackChartDomain C σ hSmooth y U =
      (arakelovGreenPoleChart C σ hSmooth y).target ∩
        (arakelovGreenPoleChart C σ hSmooth y).symm ⁻¹'
          {q | q.val default ∈ complexFibreι C σ ⁻¹ᵁ U} := rfl

theorem arakelovPullbackChartDomain_isOpen (y : ComplexRationalPoint C σ) (U : C.X.Opens) :
    IsOpen (arakelovPullbackChartDomain C σ hSmooth y U) :=
  (complexFibreOpenLineFrameChart C σ hSmooth _ _ _).open_target

theorem arakelovCenter_mem_iff (q : ComplexRationalPoint C σ) (U : C.X.Opens) :
    q.val default ∈ complexFibreι C σ ⁻¹ᵁ U ↔ arakelovComplexPointCenter C σ q ∈ U := by
  rw [arakelovComplexPointCenter_eq]
  rfl

/-- A point of the chart source lies over `U` iff its chart value is in the chart domain. -/
theorem arakelovPullbackChartDomain_mem_iff (y q : ComplexRationalPoint C σ) (U : C.X.Opens)
    (hqs : q ∈ (arakelovGreenPoleChart C σ hSmooth y).source) :
    arakelovGreenPoleChart C σ hSmooth y q ∈ arakelovPullbackChartDomain C σ hSmooth y U ↔
      arakelovComplexPointCenter C σ q ∈ U := by
  rw [arakelovPullbackChartDomain_eq, ← arakelovCenter_mem_iff]
  have hl := (arakelovGreenPoleChart C σ hSmooth y).left_inv hqs
  constructor
  · intro h
    have h2 : ((arakelovGreenPoleChart C σ hSmooth y).symm
        (arakelovGreenPoleChart C σ hSmooth y q)).val default ∈ complexFibreι C σ ⁻¹ᵁ U := h.2
    rwa [hl] at h2
  · intro h
    refine ⟨(arakelovGreenPoleChart C σ hSmooth y).map_source hqs, ?_⟩
    have h2 : ((arakelovGreenPoleChart C σ hSmooth y).symm
        (arakelovGreenPoleChart C σ hSmooth y q)).val default ∈ complexFibreι C σ ⁻¹ᵁ U := by
      rwa [hl]
    exact h2

/-- **Point values through the chart.** -/
theorem arakelovValue_eq_chartCoefficient (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (b : Γ(C.X, U)) (q : ComplexRationalPoint C σ) (hqU : arakelovComplexPointCenter C σ q ∈ U)
    (hqs : q ∈ (arakelovGreenPoleChart C σ hSmooth y).source) :
    arakelovComplexPointValue C σ q (C.X.presheaf.germ U _ hqU b) =
      arakelovPullbackChartCoefficient C σ hSmooth y U b (arakelovGreenPoleChart C σ hSmooth y q) := by
  have hqV := (arakelovCenter_mem_iff C σ q U).mpr hqU
  have hz := (arakelovPullbackChartDomain_mem_iff C σ hSmooth y q U hqs).mpr hqU
  rw [arakelovComplexPointValue_germ_eq_sectionEvaluation C σ q U hqU b _ le_rfl
      (complexRationalPointLift C σ _ q hqV) (complexRationalPointLift_inclusion C σ _ q hqV)]
  exact (arakelovStructureSection_chartCoefficient_apply C σ hSmooth y _ _ _ hz _
    (by rw [complexRationalPointLift_inclusion, (arakelovGreenPoleChart C σ hSmooth y).left_inv hqs])).symm

/-- The chart coefficient of a unit is holomorphic and nonvanishing on its domain. -/
theorem arakelovPullbackChartCoefficient_unit (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (b : Γ(C.X, U)) (hb : IsUnit b) :
    AnalyticOnNhd ℂ (arakelovPullbackChartCoefficient C σ hSmooth y U b)
        (arakelovPullbackChartDomain C σ hSmooth y U) ∧
      ∀ z ∈ arakelovPullbackChartDomain C σ hSmooth y U,
        arakelovPullbackChartCoefficient C σ hSmooth y U b z ≠ 0 := by
  refine ⟨arakelovStructureSection_chartCoefficient_analyticOnNhd C σ hSmooth y _ _, ?_⟩
  intro z hz
  have hz' := hz
  rw [arakelovPullbackChartDomain_eq] at hz'
  unfold arakelovPullbackChartCoefficient
  rw [arakelovStructureSection_chartCoefficient_apply C σ hSmooth y _ _ z hz
    (complexRationalPointLift C σ _ _ hz'.2) (complexRationalPointLift_inclusion C σ _ _ _)]
  unfold AffineSchemePoint.sectionEvaluation
  exact ((hb.map ((complexFibreι C σ).appLE U (complexFibreι C σ ⁻¹ᵁ U) le_rfl).hom).map
    _).ne_zero

end Chart

end ArithCoh.Faltings.RR
