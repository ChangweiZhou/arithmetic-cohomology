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
  `arakelovPrincipalLogAbsCurrent_holds` and **`arakelovPrincipal_pair_eq_zero_of_uniformizer`** (M5b with the
  in-support balance `hS` and `ArakelovComplexPointUniformizer` as the only inputs).

Private names of other modules used: `primeHorizontalOrderedPoints_nodup`
(`FaltingsPrimeHorizontalOrderedKernelIso`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter TopologicalSpace
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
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

/-! ### Algebra at the centre -/

section Points
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovLFPTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovLFPMeasurableSpaceW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

theorem arakelovListSingleSum_apply {α : Type*} (l : List α) (y : α) :
    (l.map fun x => Finsupp.single x (1 : ℤ)).sum y = (l.count y : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons, Finsupp.single_apply]
    by_cases h : a = y
    · subst h; simp; ring
    · simp [h]

theorem arakelovPrimePoints_nodup (q : RR.Prime C) (w : InfinitePlace K) :
    (arakelovPrimePoints C hregular hdim q w).Nodup := by
  unfold arakelovPrimePoints
  split_ifs with hq
  · letI : IsIntegral (RR.horizontalCartier C hregular hdim q hq).D :=
      RR.horizontalCartier_isIntegral C hregular hdim q hq
    exact orderedNodup% C _ w.embedding
  · exact List.nodup_nil

/-- `(div f)_{w,y} = ord_q f` for `y ∈ q_w`. -/
theorem arakelovPrincipalComplexDivisor_apply_of_mem (f : C.X.functionFieldˣ) (w : InfinitePlace K)
    (q : RR.Prime C) (hq : q ∈ (actualRRFiniteOrdDivisor C hregular f).support)
    (y : ComplexRationalPoint C w.embedding) (hy : y ∈ arakelovPrimePoints C hregular hdim q w) :
    arakelovPrincipalComplexDivisor C hregular hdim f w y = actualRRFiniteOrdDivisor C hregular f q := by
  have hc := (arakelovPrimePoints_center C hregular hdim q w y hy).2
  unfold arakelovPrincipalComplexDivisor
  rw [Finsupp.finset_sum_apply, Finset.sum_eq_single q]
  · rw [Finsupp.smul_apply, smul_eq_mul, arakelovListSingleSum_apply,
      List.count_eq_one_of_mem (arakelovPrimePoints_nodup C hregular hdim q w) hy]
    simp
  · intro q' _ hq'
    rw [Finsupp.smul_apply, arakelovListSingleSum_apply, List.count_eq_zero.mpr, Nat.cast_zero,
      smul_zero]
    intro hy'
    apply hq'
    exact Subtype.ext ((arakelovPrimePoints_center C hregular hdim q' w y hy').2.symm.trans hc)
  · intro h; exact absurd hq h

/-- At a codimension-one point, `f = u · ϖⁿ` with `ϖ` a uniformizer and `n = ord f`. -/
theorem arakelovStalk_uniformizer_factor (x : C.X)
    (hx : ringKrullDim (C.X.presheaf.stalk x) = 1) (f : C.X.functionFieldˣ) :
    ∃ (ϖ : C.X.presheaf.stalk x) (u : (C.X.presheaf.stalk x)ˣ),
      IsLocalRing.maximalIdeal (C.X.presheaf.stalk x) = Ideal.span {ϖ} ∧ ϖ ≠ 0 ∧
      (f : C.X.functionField) = algebraMap _ C.X.functionField (u : C.X.presheaf.stalk x) *
        (algebraMap _ C.X.functionField ϖ) ^ frrCanonicalOrdAt C hregular x hx f := by
  haveI := frrCanonical_stalk_dvr C hregular x hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (C.X.presheaf.stalk x)
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hm := hϖ.maximalIdeal_eq
  have ha0 : algebraMap (C.X.presheaf.stalk x) C.X.functionField ϖ ≠ 0 := by
    intro h; apply hϖ0; apply arakelovStalk_eq_of_algebraMap_eq; rw [h, map_zero]
  set n := frrCanonicalOrdAt C hregular x hx f
  let a : C.X.functionFieldˣ := Units.mk0 _ ha0
  have ha1 : frrCanonicalOrdAt C hregular x hx a = 1 :=
    frrCanonicalOrdAt_irreducible hx a ϖ hm rfl
  have h0 : frrCanonicalOrdAt C hregular x hx (f * a ^ (-n)) = 0 := by
    rw [frrCanonicalOrdAt_mul, frrCanonicalOrdAt_zpow, ha1]; ring
  obtain ⟨u, hu⟩ := (frrCanonicalOrdAt_eq_zero_iff hx _).mp h0
  refine ⟨ϖ, u, hm, hϖ0, ?_⟩
  rw [← hu, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_assoc,
    ← zpow_add₀ ha0, neg_add_cancel, zpow_zero, mul_one]

theorem arakelovRingHom_units_zpow {R F : Type*} [CommRing R] [Field F] (φ : R →+* F) (v : Rˣ)
    (n : ℤ) : φ ((v ^ n : Rˣ) : R) = (φ v) ^ n := by
  have h := congrArg Units.val (map_zpow (Units.map (φ : R →* F)) v n)
  rw [Units.val_zpow_eq_zpow_val, Units.coe_map, Units.coe_map] at h
  exact h

/-- **Named algebraic Prop (unramifiedness of `X_σ → X` at complex points).** If the maximal
ideal of the stalk at the centre of a complex point `y` is generated by the germ of
`π ∈ Γ(U, O)` (and is nonzero), the pull-back of `π` generates the point ideal of `y` on some
affine open of `X_σ`. (True because the residue field of the centre is a finite separable
extension of `K`, so the fibre of `X_σ → X` over the centre is reduced.) -/
def ArakelovComplexPointUniformizer : Prop :=
  ∀ (σ : K →+* ℂ) (y : ComplexRationalPoint C σ) (U : C.X.Opens)
    (hU : arakelovComplexPointCenter C σ y ∈ U) (π : Γ(C.X, U)),
    IsLocalRing.maximalIdeal (C.X.presheaf.stalk (arakelovComplexPointCenter C σ y)) =
        Ideal.span {C.X.presheaf.germ U _ hU π} →
    C.X.presheaf.germ U _ hU π ≠ 0 →
    ∃ (W : (complexFibre C σ).Opens) (hW : IsAffineOpen W) (hWU : W ≤ complexFibreι C σ ⁻¹ᵁ U),
      y.val default ∈ W ∧
        (y.val).ker.ideal ⟨W, hW⟩ = Ideal.span {(complexFibreι C σ).appLE U W hWU π}

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

/-- **The local form at a point of `div f`.** -/
theorem arakelovPrincipalLogAbs_localForm_at (hP : ArakelovComplexPointUniformizer C)
    (f : C.X.functionFieldˣ) (w : InfinitePlace K) (y : ComplexRationalPoint C w.embedding)
    (hy : y ∈ arakelovPrincipalPointSet C hregular hdim f w) :
    ArakelovLogLocalFormAt C hSmooth w.embedding (A w)
      (arakelovLogAbs C w.embedding (f : C.X.functionField))
      (arakelovPrincipalComplexDivisor C hregular hdim f w) y := by
  haveI : T2Space (ComplexRationalPoint C w.embedding) := complexRationalPoint_t2Space C w.embedding
  set Z := arakelovPrincipalPointSet C hregular hdim f w
  set D := arakelovPrincipalComplexDivisor C hregular hdim f w
  set Φ := arakelovGreenPoleChart C w.embedding hSmooth y
  set z₀ := Φ y
  obtain ⟨q, hqf, hyq⟩ : ∃ q ∈ (actualRRFiniteOrdDivisor C hregular f).support,
      y ∈ arakelovPrimePoints C hregular hdim q w := by
    obtain ⟨q, hq, h⟩ := Finset.mem_biUnion.mp hy
    exact ⟨q, hq, List.mem_toFinset.mp h⟩
  have hcen := (arakelovPrimePoints_center C hregular hdim q w y hyq).2
  set x := arakelovComplexPointCenter C w.embedding y
  have hx : ringKrullDim (C.X.presheaf.stalk x) = 1 := by rw [hcen]; exact q.2
  have hDy : D y = frrCanonicalOrdAt C hregular x hx f := by
    rw [arakelovPrincipalComplexDivisor_apply_of_mem C hregular hdim f w q hqf y hyq,
      actualRRFiniteOrdDivisor_apply]
    have key : ∀ (x' : C.X) (_ : x' = q.1) (hx' : ringKrullDim (C.X.presheaf.stalk x') = 1),
        frrCanonicalOrdAt C hregular x' hx' f = frrCanonicalOrdAt C hregular q.1 q.2 f := by
      rintro x' rfl hx'; rfl
    exact (key x hcen hx).symm
  set n := frrCanonicalOrdAt C hregular x hx f
  obtain ⟨ϖ, u, hm, hϖ0, hfac⟩ := arakelovStalk_uniformizer_factor C hregular x hx f
  -- regular representatives of `ϖ` and `u`
  obtain ⟨Uπ, hxUπ, π, hπ⟩ := C.X.presheaf.germ_exist x ϖ
  obtain ⟨Uu, hxUu, tu, htu⟩ := C.X.presheaf.germ_exist x (u : C.X.presheaf.stalk x)
  have hu' : IsUnit (C.X.presheaf.germ Uu x hxUu tu) := htu ▸ u.isUnit
  set U' := C.X.basicOpen tu
  have hxU' : x ∈ U' := (Scheme.mem_basicOpen C.X tu x hxUu).mpr hu'
  let tu' : Γ(C.X, U') := C.X.presheaf.map (homOfLE (C.X.basicOpen_le tu)).op tu
  have htu'u : IsUnit tu' := C.X.toRingedSpace.isUnit_res_basicOpen tu
  have hAu : ∀ (x' : C.X) (hx' : x' ∈ U'), algebraMap _ C.X.functionField
      (C.X.presheaf.germ U' x' hx' tu') = algebraMap _ C.X.functionField (u : C.X.presheaf.stalk x) := by
    intro x' hx'
    have hres : C.X.presheaf.germ U' x' hx' tu' =
        C.X.presheaf.germ Uu x' (C.X.basicOpen_le tu hx') tu :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    rw [hres, arakelovStalk_algebraMap_germ_eq Uu x' x _ hxUu tu, htu]
  have hAπ : ∀ (x' : C.X) (hx' : x' ∈ Uπ), algebraMap _ C.X.functionField
      (C.X.presheaf.germ Uπ x' hx' π) = algebraMap _ C.X.functionField ϖ := by
    intro x' hx'
    rw [arakelovStalk_algebraMap_germ_eq Uπ x' x hx' hxUπ π, hπ]
  -- the simple zero of `ϖ`
  have hϖ' : IsLocalRing.maximalIdeal (C.X.presheaf.stalk x) =
      Ideal.span {C.X.presheaf.germ Uπ x hxUπ π} := by rw [hπ]; exact hm
  obtain ⟨W, hW, hWU, hyW, hI⟩ := hP w.embedding y Uπ hxUπ π hϖ' (by rw [hπ]; exact hϖ0)
  obtain ⟨hgA, hg0, hgd⟩ := arakelovUniformizer_chartCoefficient_simpleZero C w.embedding hSmooth y
    Uπ π W hW hWU hyW hI
  set gπ := arakelovPullbackChartCoefficient C w.embedding hSmooth y Uπ π
  obtain ⟨hhA, -, hfacπ, hhev⟩ := analytic_simpleParameter_factor hgA hg0 hgd
  set h := dslope gπ z₀
  obtain ⟨N, hNsub, hNo, hz₀N⟩ := eventually_nhds_iff.mp (hhA.eventually_analyticAt.and hhev)
  -- the unit part
  set gu := arakelovPullbackChartCoefficient C w.embedding hSmooth y U' tu'
  obtain ⟨hguA, hgu0⟩ := arakelovPullbackChartCoefficient_unit C w.embedding hSmooth y U' tu' htu'u
  have hys : y ∈ Φ.source := complexFibreLineFrameChart_mem_source C w.embedding hSmooth _ _
  set Z' : Set (ComplexRationalPoint C w.embedding) := (Z : Set _) \ {y}
  have hZ'c : IsClosed Z' := (Z.finite_toSet.diff).isClosed
  let T1 := arakelovPullbackChartDomain C w.embedding hSmooth y U' ∩ N ∩
    arakelovPullbackChartDomain C w.embedding hSmooth y Uπ ∩ (Φ.target ∩ Φ.symm ⁻¹' Z'ᶜ)
  have hT1o : IsOpen T1 :=
    (((arakelovPullbackChartDomain_isOpen C w.embedding hSmooth y U').inter hNo).inter
      (arakelovPullbackChartDomain_isOpen C w.embedding hSmooth y Uπ)).inter
      (Φ.isOpen_inter_preimage_symm hZ'c.isOpen_compl)
  have hyT1 : z₀ ∈ T1 := by
    refine ⟨⟨⟨(arakelovPullbackChartDomain_mem_iff C w.embedding hSmooth y y U' hys).mpr hxU',
      hz₀N⟩, (arakelovPullbackChartDomain_mem_iff C w.embedding hSmooth y y Uπ hys).mpr hxUπ⟩,
      Φ.map_source hys, ?_⟩
    show Φ.symm (Φ y) ∉ Z'
    rw [Φ.left_inv hys]
    exact fun h' => h'.2 rfl
  have hT1t : T1 ⊆ Φ.target := fun z hz => hz.2.1
  let G : ℂ → ℂ := fun z => gu z * h z ^ n
  have hG : AnalyticOnNhd ℂ G T1 := fun z hz =>
    (hguA z hz.1.1.1).mul ((hNsub z hz.1.1.2).1.zpow (hNsub z hz.1.1.2).2)
  have hG0 : ∀ z ∈ T1, G z ≠ 0 := fun z hz =>
    mul_ne_zero (hgu0 z hz.1.1.1) (zpow_ne_zero n (hNsub z hz.1.1.2).2)
  obtain ⟨H, W1, hW1o, hyW1, hW1s, hW1T, hHre, hHval, hLF⟩ :=
    arakelovChartLogNorm_harmonicExtension C w.embedding hSmooth (A w) y T1 hT1o hT1t hyT1 G hG hG0
  have hDsupp := arakelovPrincipalComplexDivisor_support C hregular hdim f w
  refine ⟨W1, hW1o, hyW1, hW1s, ?_, H, hHre, hLF, ?_⟩
  · intro x' hx' hx'W
    by_contra hne
    have h1 := (hW1T x' hx'W).2.2
    change Φ.symm (Φ x') ∉ Z' at h1
    rw [Φ.left_inv (hW1s hx'W)] at h1
    exact h1 ⟨hDsupp hx', hne⟩
  · intro q' hq' hq'y
    have hq's := hW1s hq'
    have hT := hW1T q' hq'
    have hcu : arakelovComplexPointCenter C w.embedding q' ∈ U' :=
      (arakelovPullbackChartDomain_mem_iff C w.embedding hSmooth y q' U' hq's).mp hT.1.1.1
    have hcπ : arakelovComplexPointCenter C w.embedding q' ∈ Uπ :=
      (arakelovPullbackChartDomain_mem_iff C w.embedding hSmooth y q' Uπ hq's).mp hT.1.2
    have hhq := (hNsub _ hT.1.1.2).2
    have hgq := hgu0 _ hT.1.1.1
    have hne : Φ q' - z₀ ≠ 0 := sub_ne_zero.mpr (fun h' => hq'y (Φ.injOn hq's hys h'))
    have hvπ : arakelovComplexPointValue C w.embedding q' (C.X.presheaf.germ Uπ _ hcπ π) =
        (Φ q' - z₀) * h (Φ q') := by
      rw [arakelovValue_eq_chartCoefficient C w.embedding hSmooth y Uπ π q' hcπ hq's]
      exact hfacπ _
    have hvu : arakelovComplexPointValue C w.embedding q' (C.X.presheaf.germ U' _ hcu tu') =
        gu (Φ q') := arakelovValue_eq_chartCoefficient C w.embedding hSmooth y U' tu' q' hcu hq's
    have hπne : arakelovComplexPointValue C w.embedding q' (C.X.presheaf.germ Uπ _ hcπ π) ≠ 0 := by
      rw [hvπ]; exact mul_ne_zero hne hhq
    have hπunit : IsUnit (C.X.presheaf.germ Uπ _ hcπ π) :=
      isUnit_of_map_unit (Scheme.stalkClosedPointTo
        (ComplexRationalPoint.toArithmetic C w.embedding q')).hom _ (Ne.isUnit hπne)
    let s : C.X.presheaf.stalk (arakelovComplexPointCenter C w.embedding q') :=
      C.X.presheaf.germ U' _ hcu tu' * ((hπunit.unit ^ n : (C.X.presheaf.stalk _)ˣ) : _)
    have hs : algebraMap _ C.X.functionField s = f := by
      simp only [s, map_mul, arakelovRingHom_units_zpow, IsUnit.unit_spec]
      rw [hAu _ hcu, hAπ _ hcπ, hfac]
    rw [arakelovLogAbs_eq_of_germ C w.embedding _ q' s hs, hDy, hHval q' hq']
    have hval : arakelovComplexPointValue C w.embedding q' s =
        gu (Φ q') * ((Φ q' - z₀) * h (Φ q')) ^ n := by
      simp only [s, map_mul, arakelovRingHom_units_zpow, IsUnit.unit_spec]
      rw [hvu, hvπ]
    rw [hval]
    have e1 : ‖gu (Φ q')‖ ≠ 0 := norm_ne_zero_iff.mpr hgq
    have e2 : ‖Φ q' - z₀‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    have e3 : ‖h (Φ q')‖ ≠ 0 := norm_ne_zero_iff.mpr hhq
    change Real.log ‖gu (Φ q') * ((Φ q' - z₀) * h (Φ q')) ^ n‖ =
      (n : ℝ) * Real.log ‖Φ q' - z₀‖ + Real.log ‖gu (Φ q') * h (Φ q') ^ n‖
    rw [norm_mul, norm_zpow, norm_mul, norm_mul, norm_zpow, Real.log_mul e1 (zpow_ne_zero _
      (mul_ne_zero e2 e3)), Real.log_zpow, Real.log_mul e2 e3, Real.log_mul e1 (zpow_ne_zero _ e3),
      Real.log_zpow]
    ring

/-- **`ArakelovPrincipalLogAbsLocalFormAtPoints` holds** (given the uniformizer Prop). -/
theorem arakelovPrincipalLogAbsLocalFormAtPoints_holds (hP : ArakelovComplexPointUniformizer C)
    (f : C.X.functionFieldˣ) :
    ArakelovPrincipalLogAbsLocalFormAtPoints C hregular hdim hSmooth A f :=
  fun w y hy => arakelovPrincipalLogAbs_localForm_at C hregular hdim hSmooth A hP f w y hy

/-- **`ArakelovPrincipalLogAbsLocalForm` holds.** -/
theorem arakelovPrincipalLogAbsLocalForm_holds (hP : ArakelovComplexPointUniformizer C)
    (f : C.X.functionFieldˣ) : ArakelovPrincipalLogAbsLocalForm C hregular hdim hSmooth A f :=
  arakelovPrincipalLogAbsLocalForm_of_atPoints C hregular hdim hSmooth A f
    (arakelovPrincipalLogAbsLocalFormAtPoints_holds C hregular hdim hSmooth A hP f)

/-- **Poincaré–Lelong for `log |f|_w`: `ArakelovPrincipalLogAbsCurrent` holds.** -/
theorem arakelovPrincipalLogAbsCurrent_holds (hP : ArakelovComplexPointUniformizer C)
    (f : C.X.functionFieldˣ) : ArakelovPrincipalLogAbsCurrent C hregular hdim hSmooth P A f :=
  arakelovPrincipalLogAbsCurrent_of_atPoints C hregular hdim hSmooth P A f
    (arakelovPrincipalLogAbsLocalFormAtPoints_holds C hregular hdim hSmooth A hP f)

variable (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **M5b**, `(div f, D) = 0`, from the in-support balance `hS` (and the algebraic
`ArakelovComplexPointUniformizer`) only. -/
theorem arakelovPrincipal_pair_eq_zero_of_uniformizer (hP : ArakelovComplexPointUniformizer C)
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_of_logAbsCurrent C hregular hdim hSmooth P A hConnected S f
    (arakelovPrincipalLogAbsCurrent_holds C hregular hdim hSmooth P A hP f) hS D

end Points

end ArithCoh.Faltings.RR
