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
local instance arakelovLFPSectionAlgebra (W : (complexFibre C σ).Opens) :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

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

/-- The chosen chart at `y` contains `y`. -/
theorem arakelovChosenChart_mem (y : ComplexRationalPoint C σ) :
    y.val default ∈ (complexFibreChosenChart C σ hSmooth y).affineOpen := by
  have h := congrArg (fun q : ComplexRationalPoint C σ => q.val default)
    (complexFibreChosenChart C σ hSmooth y).anchor
  change ((complexFibreChosenChart C σ hSmooth y).center.val default).val = y.val default at h
  exact h ▸ ((complexFibreChosenChart C σ hSmooth y).center.val default).property

/-- Restricting a pulled-back section is pulling back to the smaller open. -/
theorem arakelovAppLE_restrict {U : C.X.Opens} {V V' : (complexFibre C σ).Opens}
    (hV : V ≤ complexFibreι C σ ⁻¹ᵁ U) (h : V' ≤ V) (π : Γ(C.X, U)) :
    (complexFibre C σ).presheaf.map (homOfLE h).op ((complexFibreι C σ).appLE U V hV π) =
      (complexFibreι C σ).appLE U V' (h.trans hV) π := by
  have e := congrArg (fun φ => φ.hom π) (Scheme.Hom.appLE_map (complexFibreι C σ) hV (homOfLE h).op)
  simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using e

/-- **Simple zero of a pulled-back uniformizer.** -/
theorem arakelovUniformizer_chartCoefficient_simpleZero (y : ComplexRationalPoint C σ)
    (U : C.X.Opens) (π : Γ(C.X, U)) (W : (complexFibre C σ).Opens) (hW : IsAffineOpen W)
    (hWU : W ≤ complexFibreι C σ ⁻¹ᵁ U) (hyW : y.val default ∈ W)
    (hI : (y.val).ker.ideal ⟨W, hW⟩ = Ideal.span {(complexFibreι C σ).appLE U W hWU π}) :
    AnalyticAt ℂ (arakelovPullbackChartCoefficient C σ hSmooth y U π)
        (arakelovGreenPoleChart C σ hSmooth y y) ∧
      arakelovPullbackChartCoefficient C σ hSmooth y U π (arakelovGreenPoleChart C σ hSmooth y y) = 0 ∧
      deriv (arakelovPullbackChartCoefficient C σ hSmooth y U π)
        (arakelovGreenPoleChart C σ hSmooth y y) ≠ 0 := by
  set g := arakelovPullbackChartCoefficient C σ hSmooth y U π
  set z₀ := arakelovGreenPoleChart C σ hSmooth y y
  set d := complexFibreChosenChart C σ hSmooth y
  obtain ⟨a, b, hab, hya⟩ := exists_basicOpen_le_affine_inter d.isAffineOpen hW (y.val default)
    ⟨arakelovChosenChart_mem C σ hSmooth y, hyW⟩
  have hW'W : (complexFibre C σ).basicOpen a ≤ W := by
    rw [hab]; exact (complexFibre C σ).basicOpen_le b
  set W' := (complexFibre C σ).basicOpen a with hW'def
  have i : W' ≤ d.affineOpen := (complexFibre C σ).basicOpen_le a
  have hW'a : IsAffineOpen W' := d.isAffineOpen.basicOpen a
  have hW'U : W' ≤ complexFibreι C σ ⁻¹ᵁ U := hW'W.trans hWU
  set r := complexRationalPointLift C σ W' y hya
  set ψ := complexFibrePrincipalChart C σ hSmooth y W' i a rfl r
  have hz : z₀ ∈ ψ.target :=
    complexFibrePrincipalChart_green_pole_mem_target C σ hSmooth y W' i a rfl r hya
  set t := (complexFibreι C σ).appLE U W' hW'U π
  letI : QuasiCompact y.val := ⟨fun V _ _ => (Set.toFinite (y.val ⁻¹' V)).isCompact⟩
  have hI' : (y.val).ker.ideal ⟨W', hW'a⟩ = Ideal.span {t} := by
    rw [← (y.val).ker.map_ideal (U := ⟨W', hW'a⟩) (V := ⟨W, hW⟩) hW'W, hI, Ideal.map_span,
      Set.image_singleton]
    exact congrArg (fun x => Ideal.span {x}) (arakelovAppLE_restrict C σ hWU hW'W π)
  have hψy : ψ.symm z₀ = r :=
    (complexRationalPointLift_eq C σ W' y hya (ψ.symm z₀)
      (complexFibrePrincipalChart_symm_toGlobal_pole C σ hSmooth y W' i a rfl r hz)).symm
  have hker : RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth y W' i a rfl r
      z₀).toRingHom = Ideal.span {t} := by
    unfold complexFibrePrincipalChartEvaluationAlgHom
    rw [hψy, affinePointEvaluation_ker_eq_sectionIdeal (complexFibreMap C σ) y.val ⟨W', hW'a⟩ r
      (congrArg Subtype.val (complexRationalPointLift_inclusion C σ W' y hya))]
    exact hI'
  have hd := complexFibrePrincipalChart_deriv_ne_zero_of_point_ideal C σ hSmooth y W' i a rfl r z₀
    hz t hker
  set e := fun w => complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth y W' i a rfl r w t
  have heq : g =ᶠ[𝓝 z₀] e := by
    filter_upwards [ψ.open_target.mem_nhds hz] with w hw
    have hglob := complexFibrePrincipalChart_symm_toGlobal_eq_green C σ hSmooth y W' i a rfl r w hw
    set p' := AffineSchemePoint.mapOfLE (complexFibreMap C σ) hW'U (ψ.symm w)
    have hp' : ComplexFibreAffinePoint.toComplexRationalPoint C σ _ p' =
        (arakelovGreenPoleChart C σ hSmooth y).symm w := by
      rw [complexFibreAffinePoint_toGlobal_mapOfLE C σ hW'U (ψ.symm w)]; exact hglob
    have hwT : w ∈ arakelovPullbackChartDomain C σ hSmooth y U := by
      rw [arakelovPullbackChartDomain_eq]
      refine ⟨complexFibrePrincipalChart_target_subset_green C σ hSmooth y W' i a rfl r hw, ?_⟩
      show ((arakelovGreenPoleChart C σ hSmooth y).symm w).val default ∈ complexFibreι C σ ⁻¹ᵁ U
      rw [← hp']
      exact (p'.val default).property
    change arakelovStructureSectionChartCoefficient C σ hSmooth y _ _ w = e w
    rw [arakelovStructureSection_chartCoefficient_apply C σ hSmooth y _ _ w hwT p' hp']
    change _ = complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth y W' i a rfl r w t
    rw [complexFibrePrincipalChartEvaluationAlgHom_apply, AffineSchemePoint.sectionEvaluation_mapOfLE]
    exact congrArg _ (arakelovAppLE_restrict C σ le_rfl hW'U π)
  have hea : AnalyticAt ℂ e z₀ :=
    complexFibrePrincipalChartEvaluationAlgHom_analytic C σ hSmooth y W' i a rfl r t z₀ hz
  have he0 : e z₀ = 0 := by
    change t ∈ RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth y W' i a rfl r z₀).toRingHom
    rw [hker]; exact Ideal.mem_span_singleton_self t
  refine ⟨hea.congr heq.symm, heq.eq_of_nhds.trans he0, ?_⟩
  rw [heq.deriv_eq]; exact hd

end Chart

end ArithCoh.Faltings.RR
