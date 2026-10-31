import RequestProject.Archimedean.ComplexFibreAnalyticRRDolbeault
import RequestProject.Archimedean.ComplexFibreAnalyticRRLocal
import RequestProject.Archimedean.ComplexFibreMittagLeffler
import RequestProject.Archimedean.ComplexFibreComplementaryFiniteDimensional
import RequestProject.Archimedean.ComplexFibreLineDolbeaultSheafCohomology


/-! # Dolbeault Mittag-Leffler on `X_σ`: simple-pole classes exhaust `H¹(X_σ^an, O)`

The analytic counterpart of `ArakelovGagaH1UnitSurjective`, derived from MDol's Dolbeault
solvability for finite sums of chart forms (`complexFibreRR_exists_dbar_primitive_sum`, which
extends `complexFibreMLChartForm_exists_dbar_primitive`), the Cauchy–Pompeiu identity
`complexFibreRR_cauchyPompeiu`, and a smooth partition of unity.

* `arakelovML_simplePole_integral`: `∫ t · ∂̄χ/(z - z₀) = -π t(z₀)` for `t` holomorphic.
* `arakelovMLEval_span`: point evaluations span the dual of the (finite-dimensional)
  complementary holomorphic sections.
* `arakelovDolbeaultMittagLeffler_chartForms`: a finite sum `X` of chart forms satisfies
  `X.form + Y.form = ∂̄ s` for a finite family `Y` of simple-pole forms `∂̄(c_k χ_k/(z - z_k))`.
* `arakelovMLDecomposition_form`: every smooth (0,1)-form is the sum of its partition pieces
  (chart forms).
* **`arakelovDolbeaultMittagLeffler`**: every smooth (0,1)-form `α` satisfies
  `∂̄ s = α + Y.form` with `Y` simple poles; **`arakelovH1Unit_eq_connecting_simplePoles`**: every
  class of `H¹(X_σ^an, O)` is the Dolbeault connecting image of `-Y.form`.

In the language of principal parts: the map "simple-pole principal parts → H¹_∂̄(O)",
`(z_k, c_k) ↦ [∂̄(c_k χ_k/(z - z_k))]`, is surjective.
-/
noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open scoped ContDiff Topology Distributions

namespace ArithCoh.Faltings.RiemannRochConstruction

/-! ### Plane lemmas -/

/-- A function continuous on an open set times a continuous compactly supported function
supported in it is integrable. -/
theorem arakelovML_integrable_mul {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContinuousOn f U) (hg : Continuous g) (hs : tsupport g ⊆ U) (hc : HasCompactSupport g) :
    Integrable (fun z => f z * g z) := by
  have hcont : Continuous (fun z => f z * g z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ U
    · exact (hf.continuousAt (hU.mem_nhds hz)).mul hg.continuousAt
    · have hz' : z ∉ tsupport g := fun h => hz (hs h)
      have hev : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz'
      have hev' : (fun z => f z * g z) =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hev] with w hw
        rw [hw, Pi.zero_apply, mul_zero]
      exact (continuousAt_const.congr hev'.symm)
  exact hcont.integrable_of_hasCompactSupport hc.mul_left

section Plane
variable {Ω : Opens ℂ} (χ : 𝓓(Ω, ℂ)) {z₀ : ℂ} (hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1)
include hχ1

/-- **The simple-pole pairing.** For `t` holomorphic on `Ω ∋ z₀`,
`∫ t · ∂̄χ/(z - z₀) = -π t(z₀)`. -/
theorem arakelovML_simplePole_integral {t : ℂ → ℂ} (ht : AnalyticOnNhd ℂ t Ω) (hz₀ : z₀ ∈ Ω) :
    ∫ z, t z * complexFibreMLξ χ z₀ z = -(Real.pi : ℂ) * t z₀ := by
  have hξc : Continuous (complexFibreMLξ χ z₀) := (complexFibreMLξ_contDiff hχ1).continuous
  have hξs : tsupport (complexFibreMLξ χ z₀) ⊆ Ω :=
    complexFibreMLξ_tsupport.trans χ.tsupport_subset
  have hξk : HasCompactSupport (complexFibreMLξ χ z₀) := complexFibreMLξ_hasCompactSupport
  have hi1 : Integrable (fun z => t z * complexFibreMLξ χ z₀ z) :=
    arakelovML_integrable_mul Ω.isOpen ht.continuousOn hξc hξs hξk
  have hi2 : Integrable (fun z => t z₀ * complexFibreMLξ χ z₀ z) :=
    (hξc.integrable_of_hasCompactSupport hξk).const_mul _
  have h0 := complexFibreMLξ_integral_eq_zero hχ1 (t := fun z => t z - t z₀)
    (ht.sub analyticOnNhd_const) hz₀ (sub_self _)
  have hsplit : (fun z => (t z - t z₀) * complexFibreMLξ χ z₀ z) =
      fun z => t z * complexFibreMLξ χ z₀ z - t z₀ * complexFibreMLξ χ z₀ z := by
    funext z
    ring
  rw [hsplit, integral_sub hi1 hi2, sub_eq_zero] at h0
  rw [h0, integral_const_mul]
  have hP := complexFibreRR_cauchyPompeiu χ.hasCompactSupport (χ.contDiff.of_le (by simp)) z₀
  have hξ : (fun z => complexFibreMLξ χ z₀ z) = fun z => (z - z₀)⁻¹ * localDbar χ z := by
    funext z
    simp only [complexFibreMLξ, mul_comm]
  rw [hξ, hP, hχ1.self_of_nhds]
  ring

end Plane


/-! ### Simple-pole classes span Dolbeault `H¹(O)` -/

section Global
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)
local notation "φ" => complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
local notation "Compl" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)

local instance arakelovMLPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Evaluation of complementary holomorphic sections at a chart coordinate. -/
def arakelovMLEval (i : I) (z : ℂ) : Module.Dual ℂ Compl where
  toFun t := t.val i z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem arakelovMLCompl_finiteDimensional : FiniteDimensional ℂ Compl :=
  complexFibreComplementaryHolomorphic_finiteDimensional C σ hSmooth O
    (complexFibreCanonicalUnitPartition C σ hSmooth)
    (complexFibreSmoothAreaDensityOfPartition C σ hSmooth O (complexFibreCanonicalUnitPartition C σ hSmooth))
    (complexFibreCanonicalUnitMetric C σ hSmooth)

/-- **Point evaluations span the dual** of the complementary holomorphic sections. -/
theorem arakelovMLEval_span :
    Submodule.span ℂ {e : Module.Dual ℂ Compl | ∃ i z, z ∈ (φ i).target ∧ e = arakelovMLEval C σ hSmooth i z} =
      ⊤ := by
  haveI := arakelovMLCompl_finiteDimensional C σ hSmooth
  set W := Submodule.span ℂ
    {e : Module.Dual ℂ Compl | ∃ i z, z ∈ (φ i).target ∧ e = arakelovMLEval C σ hSmooth i z}
  have hco : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    rw [Submodule.mem_dualCoannihilator] at ht
    rw [Submodule.mem_bot]
    apply Subtype.ext
    funext i z
    by_cases hz : z ∈ (φ i).target
    · exact ht _ (Submodule.subset_span ⟨i, z, hz, rfl⟩)
    · exact t.property.2.2 i z hz
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hco, Submodule.dualAnnihilator_bot]

variable {C σ hSmooth}

theorem arakelovMLChartForms_integrable {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι) (t : Compl) (a : ι) :
    Integrable (fun z => t.val (X.chart a) z * X.coeff a z) :=
  arakelovML_integrable_mul (φ (X.chart a)).open_target (t.property.1 _).continuousOn
    (X.smooth a).continuous (X.supp a) (X.compact a)

/-- The obstruction pairing of a finite family of chart forms, as a linear functional. -/
def arakelovMLPairingDual {ι : Type} [Fintype ι] (X : ComplexFibreRRChartForms C σ hSmooth ι) :
    Module.Dual ℂ Compl where
  toFun t := X.pairing t
  map_add' t u := by
    unfold ComplexFibreRRChartForms.pairing
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_add (arakelovMLChartForms_integrable X t a) (arakelovMLChartForms_integrable X u a)]
    congr 1
    funext z
    change (t.val (X.chart a) z + u.val (X.chart a) z) * X.coeff a z = _
    ring
  map_smul' c t := by
    unfold ComplexFibreRRChartForms.pairing
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext z
    change (c * t.val (X.chart a) z) * X.coeff a z = _
    ring

variable (C σ hSmooth)

/-- A simple-pole chart datum: the coefficient `c · ∂̄χ/(z - z₀)` of `∂̄(c χ/(z - z₀))` in the
chart `i`, for a cutoff `χ` equal to `1` near `z₀`. -/
structure ArakelovMLSimplePole where
  chart : I
  Ω : Opens ℂ
  sub : (Ω : Set ℂ) ⊆ (φ chart).target
  χ : 𝓓(Ω, ℂ)
  centre : ℂ
  centre_mem : centre ∈ Ω
  one : ∀ᶠ w in 𝓝 centre, χ w = 1
  c : ℂ

variable {C σ hSmooth}

/-- The chart coefficient of a simple-pole datum. -/
def ArakelovMLSimplePole.coeff (Y : ArakelovMLSimplePole C σ hSmooth) : ℂ → ℂ :=
  fun z => Y.c * complexFibreMLξ Y.χ Y.centre z

/-- Finitely many simple poles as chart forms. -/
def arakelovMLSimplePoleForms {n : ℕ} (Y : Fin n → ArakelovMLSimplePole C σ hSmooth) :
    ComplexFibreRRChartForms C σ hSmooth (Fin n) where
  chart k := (Y k).chart
  coeff k := (Y k).coeff
  smooth k := contDiff_const.mul (complexFibreMLξ_contDiff (Y k).one)
  compact k := (complexFibreMLξ_hasCompactSupport (χ := (Y k).χ) (z₀ := (Y k).centre)).mul_left
  supp k := (tsupport_mul_subset_right (f := fun _ => (Y k).c)).trans
    (complexFibreMLξ_tsupport.trans ((Y k).χ.tsupport_subset.trans (Y k).sub))

theorem arakelovMLSimplePoleForms_pairing {n : ℕ} (Y : Fin n → ArakelovMLSimplePole C σ hSmooth)
    (t : Compl) :
    (arakelovMLSimplePoleForms Y).pairing t =
      ∑ k, (Y k).c * (-(Real.pi : ℂ) * t.val (Y k).chart (Y k).centre) := by
  unfold ComplexFibreRRChartForms.pairing
  refine Finset.sum_congr rfl fun k _ => ?_
  change ∫ z, t.val (Y k).chart z * ((Y k).c * complexFibreMLξ (Y k).χ (Y k).centre z) = _
  have h : (fun z => t.val (Y k).chart z * ((Y k).c * complexFibreMLξ (Y k).χ (Y k).centre z)) =
      fun z => (Y k).c * (t.val (Y k).chart z * complexFibreMLξ (Y k).χ (Y k).centre z) := by
    funext z
    ring
  rw [h, integral_const_mul, arakelovML_simplePole_integral (Y k).χ (Y k).one
    ((t.property.1 _).mono (Y k).sub) (Y k).centre_mem]

variable (C σ hSmooth) in
/-- Every chart coordinate carries a simple-pole datum with any prescribed coefficient. -/
theorem arakelovML_exists_simplePole (i : I) {z₀ : ℂ} (hz : z₀ ∈ (φ i).target) (c : ℂ) :
    ∃ Y : ArakelovMLSimplePole C σ hSmooth, Y.chart = i ∧ Y.centre = z₀ ∧ Y.c = c := by
  let Ω : Opens ℂ := ⟨(φ i).target, (φ i).open_target⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp Ω.isOpen _ hz
  have hsub : Metric.closedBall z₀ (ε / 2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let χR := chartCompactTargetCutoff Ω _ (isCompact_closedBall _ _) hsub
  let χ : 𝓓(Ω, ℂ) := TestFunction.postcompCLM Complex.ofRealCLM χR
  have hχ1 : ∀ᶠ w in 𝓝 z₀, χ w = 1 := by
    have h := (chartCompactTargetCutoff_eq_one_nhds Ω _ (isCompact_closedBall _ _) hsub).filter_mono
      (nhds_le_nhdsSet (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ ε / 2)))
    filter_upwards [h] with w hw
    change ((χR w : ℝ) : ℂ) = 1
    rw [hw, Complex.ofReal_one]
  exact ⟨⟨i, Ω, fun _ h => h, χ, z₀, hz, hχ1, c⟩, rfl, rfl, rfl⟩

/-- The concatenation of two finite families of chart forms. -/
def arakelovMLChartFormsSum {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : ComplexFibreRRChartForms C σ hSmooth ι) (Z : ComplexFibreRRChartForms C σ hSmooth κ) :
    ComplexFibreRRChartForms C σ hSmooth (ι ⊕ κ) where
  chart := Sum.elim X.chart Z.chart
  coeff := Sum.elim X.coeff Z.coeff
  smooth a := by cases a with | inl a => exact X.smooth a | inr a => exact Z.smooth a
  compact a := by cases a with | inl a => exact X.compact a | inr a => exact Z.compact a
  supp a := by cases a with | inl a => exact X.supp a | inr a => exact Z.supp a

theorem arakelovMLChartFormsSum_form {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : ComplexFibreRRChartForms C σ hSmooth ι) (Z : ComplexFibreRRChartForms C σ hSmooth κ) :
    (arakelovMLChartFormsSum X Z).form = X.form + Z.form := by
  unfold ComplexFibreRRChartForms.form
  rw [Fintype.sum_sum_type]
  rfl

theorem arakelovMLChartFormsSum_pairing {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : ComplexFibreRRChartForms C σ hSmooth ι) (Z : ComplexFibreRRChartForms C σ hSmooth κ)
    (t : Compl) :
    (arakelovMLChartFormsSum X Z).pairing t = X.pairing t + Z.pairing t := by
  unfold ComplexFibreRRChartForms.pairing
  rw [Fintype.sum_sum_type]
  rfl

/-- **Dolbeault Mittag-Leffler for chart forms.** Every finite sum of chart-supported smooth
(0,1)-forms is cohomologous, modulo `∂̄` of a global smooth section, to minus a finite sum of
simple-pole forms `∂̄(c_k χ_k/(z - z_k))`: `X.form + Y.form = ∂̄ s`. -/
theorem arakelovDolbeaultMittagLeffler_chartForms {ι : Type} [Fintype ι]
    (X : ComplexFibreRRChartForms C σ hSmooth ι) :
    ∃ (n : ℕ) (Y : Fin n → ArakelovMLSimplePole C σ hSmooth)
      (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤),
      complexFibreOpenLineDbar C σ hSmooth O ⊤ s = X.form + (arakelovMLSimplePoleForms Y).form := by
  have hΛ : arakelovMLPairingDual X ∈ Submodule.span ℂ
      {e : Module.Dual ℂ Compl | ∃ i z, z ∈ (φ i).target ∧ e = arakelovMLEval C σ hSmooth i z} := by
    rw [arakelovMLEval_span]
    trivial
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hΛ
  choose i z hz heq using fun k => (g k).property
  have hY := fun k => arakelovML_exists_simplePole C σ hSmooth (i k) (hz k) (f k / Real.pi)
  choose Y hYi hYz hYc using hY
  obtain ⟨s, hs⟩ := complexFibreRR_exists_dbar_primitive_sum
    (arakelovMLChartFormsSum X (arakelovMLSimplePoleForms Y)) (fun t => by
      rw [arakelovMLChartFormsSum_pairing, arakelovMLSimplePoleForms_pairing]
      have hX : X.pairing t = ∑ k, f k * t.val (i k) (z k) := by
        have h := congrArg (fun e : Module.Dual ℂ Compl => e t) hfg
        simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
        rw [← show arakelovMLPairingDual X t = X.pairing t from rfl, ← h]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [heq k]
        rfl
      rw [hX, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hYi k, hYz k, hYc k]
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
      ring)
  exact ⟨n, Y, s, hs.trans (arakelovMLChartFormsSum_form X _)⟩


/-! ### Every smooth (0,1)-form is a finite sum of chart forms -/

local notation "Ω¹" => complexFibreOpenSmoothLineOneSubmodule C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) ⊤
local notation "coef" => complexFibreOriginalFormCoefficient C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf)

/-- Two smooth (0,1)-forms with the same chart coefficients are equal. -/
theorem arakelovML_form_ext (β γ : Ω¹)
    (h : ∀ j z, z ∈ (φ j).target → coef β j z = coef γ j z) : β = γ := by
  apply Subtype.ext
  funext j zz
  obtain ⟨z, hz⟩ := zz
  rw [complexFibreOpenLine01_reconstruct C σ hSmooth O ⊤ β j ⟨z, hz⟩,
    complexFibreOpenLine01_reconstruct C σ hSmooth O ⊤ γ j ⟨z, hz⟩]
  have hj := h j z hz.1
  unfold complexFibreOriginalFormCoefficient at hj
  rw [dif_pos hz.1, dif_pos hz.1] at hj
  rw [hj]

theorem arakelovML_coef_sum {ι : Type} (S : Finset ι) (β : ι → Ω¹) (j : I) (z : ℂ) :
    coef (∑ a ∈ S, β a) j z = ∑ a ∈ S, coef (β a) j z := by
  classical
  unfold complexFibreOriginalFormCoefficient
  split_ifs with hz
  · simp only [Submodule.coe_sum, Finset.sum_apply, ContinuousLinearMap.sum_apply]
  · simp

variable (C σ hSmooth) in
/-- The partition pieces of a form: `ρ_k(φ_k⁻¹ z) · a_k(z)` in the chart `k`. -/
def arakelovMLPiece (α : Ω¹) (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    ℂ → ℂ := by
  classical
  exact fun z => if z ∈ (φ k.val).target then
    ((complexFibreCanonicalUnitPartition C σ hSmooth).weight k ((φ k.val).symm z) : ℂ) *
      coef α k.val z else 0

variable (C σ hSmooth) in
/-- The image in the chart of the support of the partition weight. -/
def arakelovMLPieceCompact (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) : Set ℂ :=
  (φ k.val) '' tsupport ((complexFibreCanonicalUnitPartition C σ hSmooth).weight k)

variable (C σ hSmooth) in
theorem arakelovMLPieceCompact_isCompact (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    IsCompact (arakelovMLPieceCompact C σ hSmooth k) := by
  haveI := complexRationalPoint_compactSpace C σ
  exact (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((φ k.val).continuousOn.mono ((complexFibreCanonicalUnitPartition C σ hSmooth).support k))

variable (C σ hSmooth) in
theorem arakelovMLPieceCompact_subset (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    arakelovMLPieceCompact C σ hSmooth k ⊆ (φ k.val).target := by
  rintro _ ⟨p, hp, rfl⟩
  exact (φ k.val).map_source ((complexFibreCanonicalUnitPartition C σ hSmooth).support k hp)

theorem arakelovMLPiece_eq_zero_of_not_mem (α : Ω¹)
    (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) {z : ℂ}
    (hz : z ∉ arakelovMLPieceCompact C σ hSmooth k) : arakelovMLPiece C σ hSmooth α k z = 0 := by
  unfold arakelovMLPiece
  split_ifs with ht
  · have hw : (complexFibreCanonicalUnitPartition C σ hSmooth).weight k ((φ k.val).symm z) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hz ⟨_, hs, (φ k.val).right_inv ht⟩
    rw [hw, Complex.ofReal_zero, zero_mul]
  · rfl

theorem arakelovMLPiece_tsupport (α : Ω¹) (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    tsupport (arakelovMLPiece C σ hSmooth α k) ⊆ arakelovMLPieceCompact C σ hSmooth k := by
  apply closure_minimal _ (arakelovMLPieceCompact_isCompact C σ hSmooth k).isClosed
  intro z hz
  by_contra h
  exact hz (arakelovMLPiece_eq_zero_of_not_mem α k h)

theorem arakelovMLPiece_contDiff (α : Ω¹) (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) :
    ContDiff ℝ ∞ (arakelovMLPiece C σ hSmooth α k) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ (φ k.val).target
  · obtain ⟨a, ha, haα⟩ := complexFibreOpenLine01_exists_smoothCoefficient C σ hSmooth O ⊤ α k.val
    have hw := (complexFibreCanonicalUnitPartition C σ hSmooth).smooth k k.val
    have hopen := (φ k.val).open_target
    have hsm : ContDiffOn ℝ ∞ (fun w => ((complexFibreCanonicalUnitPartition C σ hSmooth).weight k
        ((φ k.val).symm w) : ℂ) * a w) (φ k.val).target :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hw).mul (ha.mono (fun w hw => ⟨hw, mem_univ _⟩))
    refine (hsm.contDiffAt (hopen.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    unfold arakelovMLPiece
    rw [if_pos hw]
    congr 1
    unfold complexFibreOriginalFormCoefficient
    rw [dif_pos hw]
    exact (haα ⟨w, hw, mem_univ _⟩).symm
  · have hK := arakelovMLPieceCompact_isCompact C σ hSmooth k
    have hzK : z ∉ arakelovMLPieceCompact C σ hSmooth k :=
      fun h => hz (arakelovMLPieceCompact_subset C σ hSmooth k h)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
    exact arakelovMLPiece_eq_zero_of_not_mem α k hw

variable (C σ hSmooth) in
/-- The partition decomposition of a smooth (0,1)-form into chart forms. -/
def arakelovMLDecomposition (α : Ω¹) :
    ComplexFibreRRChartForms C σ hSmooth (complexFibreCanonicalUnitPartition C σ hSmooth).frames where
  chart k := k.val
  coeff k := arakelovMLPiece C σ hSmooth α k
  smooth k := arakelovMLPiece_contDiff α k
  compact k := (arakelovMLPieceCompact_isCompact C σ hSmooth k).of_isClosed_subset
    (isClosed_tsupport _) (arakelovMLPiece_tsupport α k)
  supp k := (arakelovMLPiece_tsupport α k).trans (arakelovMLPieceCompact_subset C σ hSmooth k)

/-- **Partition decomposition.** Every smooth (0,1)-form is the finite sum of its partition
pieces, each a chart-supported smooth form. -/
theorem arakelovMLDecomposition_form (α : Ω¹) : (arakelovMLDecomposition C σ hSmooth α).form = α := by
  apply arakelovML_form_ext
  intro j z hz
  unfold ComplexFibreRRChartForms.form
  rw [arakelovML_coef_sum]
  set X := arakelovMLDecomposition C σ hSmooth α
  have hterm : ∀ k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames,
      coef (complexFibreMLChartForm C σ hSmooth (X.chart k) (X.coeff k) (X.smooth k) (X.compact k)
        (X.supp k)) j z =
      ((complexFibreCanonicalUnitPartition C σ hSmooth).weight k ((φ j).symm z) : ℂ) * coef α j z := by
    intro k
    rw [complexFibreMLChartForm_coefficient, if_pos hz]
    by_cases hp : (φ j).symm z ∈ (φ k.val).source
    · have hjk : z ∈ ((φ j).symm.trans (φ k.val)).source := ⟨hz, hp⟩
      have htr := complexFibreOriginalFormCoefficient_transition C σ hSmooth O α j k.val hjk
      change complexFibreMLFormCoeff C σ hSmooth k.val (arakelovMLPiece C σ hSmooth α k) j z = _
      rw [complexFibreMLFormCoeff, if_pos hp]
      have hmem : (φ k.val) ((φ j).symm z) ∈ (φ k.val).target := (φ k.val).map_source hp
      unfold arakelovMLPiece
      rw [if_pos hmem, (φ k.val).left_inv hp, htr]
      simp only [complexFibreFormFrameCoefficient]
      change _ = _ * (_ * (coef α k.val ((φ k.val) ((φ j).symm z)) * _))
      ring
    · have hw : (complexFibreCanonicalUnitPartition C σ hSmooth).weight k ((φ j).symm z) = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hp ((complexFibreCanonicalUnitPartition C σ hSmooth).support k h))
      change complexFibreMLFormCoeff C σ hSmooth k.val (arakelovMLPiece C σ hSmooth α k) j z = _
      rw [complexFibreMLFormCoeff, if_neg hp, hw, Complex.ofReal_zero, zero_mul]
  rw [Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_mul, ← Complex.ofReal_sum,
    (complexFibreCanonicalUnitPartition C σ hSmooth).sum_one, Complex.ofReal_one, one_mul]

/-- **Dolbeault Mittag-Leffler.** Every smooth (0,1)-form on `X_σ` (with values in `O`) is,
modulo `∂̄` of a global smooth section, minus a finite sum of simple-pole forms
`∂̄(c_k χ_k/(z - z_k))`: `∂̄ s = α + Y.form`. So the principal-parts classes exhaust the Dolbeault
`H¹(O)`. -/
theorem arakelovDolbeaultMittagLeffler (α : Ω¹) :
    ∃ (n : ℕ) (Y : Fin n → ArakelovMLSimplePole C σ hSmooth)
      (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤),
      complexFibreOpenLineDbar C σ hSmooth O ⊤ s = α + (arakelovMLSimplePoleForms Y).form := by
  obtain ⟨n, Y, s, hs⟩ := arakelovDolbeaultMittagLeffler_chartForms (arakelovMLDecomposition C σ hSmooth α)
  exact ⟨n, Y, s, by rw [hs, arakelovMLDecomposition_form]⟩


/-- **Sheaf form.** Every class in `H¹(X_σ^an, O)` is the Dolbeault connecting image of minus a
finite sum of simple-pole forms. -/
theorem arakelovH1Unit_eq_connecting_simplePoles
    (x : (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth O).H' 1 ⊤) :
    ∃ (n : ℕ) (Y : Fin n → ArakelovMLSimplePole C σ hSmooth),
      ArithCoh.SheafCoh.connectingSections
        (complexFibreAdditiveDolbeault_shortExact C σ hSmooth O (complexFibreUnitLine_locallyRankOne C))
        ⊤ (-(arakelovMLSimplePoleForms Y).form) = x := by
  set hS := complexFibreAdditiveDolbeault_shortExact C σ hSmooth O (complexFibreUnitLine_locallyRankOne C)
  obtain ⟨w₀, rfl⟩ := complexFibreGlobalLineConnecting_surjective C σ hSmooth O
    (complexFibreUnitLine_locallyRankOne C) x
  set α : Ω¹ := (complexFibreOpenLineOneTopEquiv C σ hSmooth O).symm w₀
  obtain ⟨n, Y, s, hs⟩ := arakelovDolbeaultMittagLeffler α
  refine ⟨n, Y, ?_⟩
  have h0 : ArithCoh.SheafCoh.connectingSections hS ⊤ (α + (arakelovMLSimplePoleForms Y).form) = 0 := by
    change α + (arakelovMLSimplePoleForms Y).form ∈ (ArithCoh.SheafCoh.connectingSections hS ⊤).ker
    rw [ArithCoh.SheafCoh.connectingSections_ker]
    exact ⟨s, hs⟩
  rw [map_add] at h0
  change ArithCoh.SheafCoh.connectingSections hS ⊤ (-(arakelovMLSimplePoleForms Y).form) =
    ArithCoh.SheafCoh.connectingSections hS ⊤ α
  rw [map_neg, neg_eq_iff_add_eq_zero, add_comm, h0]

end Global

end ArithCoh.Faltings.RiemannRochConstruction
