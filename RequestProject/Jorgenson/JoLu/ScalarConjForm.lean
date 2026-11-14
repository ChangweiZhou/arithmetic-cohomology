module

public import RequestProject.Jorgenson.JoLu.ScalarConjSection
public import RequestProject.Jorgenson.JoLu.ScalarCoerc
public import RequestProject.Jorgenson.JoLu.ScalarForms

/-!
# The form-level conjugation `u ↦ ū` of the scalar fibre and capped forms

On a scalar atlas with the unit metric, complex conjugation of smooth sections (`conjSec`)
preserves the graph norm (`‖ū‖ = ‖u‖`, `‖∂̄ū‖ = ‖∂̄u‖`, `dbarEnergy_conjSec`), so it extends to a
conjugate-linear bounded map `graphConj` of the completed `∂̄`-graph with

* `‖D (graphConj u)‖ = ‖D u‖`, `‖J (graphConj u)‖ = ‖J u‖`;
* on a twist-`0` circle, `traceGraph c (graphConj u) = lpConj (traceGraph c u)`
  (`(Cφ)ₙ = conj φ₋ₙ`).

This gives a `FormConj` of `atlasClosedForm` for every trace map intertwining `graphConj` with
`traceConj`, in particular for the two-circle and two-chart cuts at twist `0`, hence
**`scalarFibreFormConj`** and **`scalarCappedFormConj`**.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory Complex
open scoped ContDiff ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarConj

open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.CappedHS
open ArithCoh.Jorgenson.JoLu.ScalarCoerc

/-! ### Fourier coefficients of a conjugate -/

theorem circleCoeff_star (r₀ : ℝ) (F : ℂ → ℂ) (n : ℤ) :
    circleCoeff r₀ (star ∘ F) n = star (circleCoeff r₀ F (-n)) := by
  unfold circleCoeff
  rw [fourierCoeffOn_eq_integral _ _ neg_pi_lt_pi,
    fourierCoeffOn_eq_integral _ _ neg_pi_lt_pi,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le,
    intervalIntegral.integral_of_le neg_pi_lt_pi.le]
  simp only [Complex.real_smul, smul_eq_mul, neg_neg, Function.comp_apply]
  rw [show ∀ x : ℂ, star x = conj x from fun _ => rfl, map_mul, ← integral_conj,
    Complex.conj_ofReal]
  congr 2
  funext θ
  rw [map_mul, fourier_neg]
  rfl

theorem lp_continuous_apply (n : ℤ) : Continuous (fun f : lp (fun _ : ℤ => ℂ) 2 => f n) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
  have h := lp.norm_apply_le_norm (p := 2) (by norm_num) (f - g) n
  simpa using h

/-! ### The graph conjugation -/

section Graph

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (h𝔛 : IsScalarAtlas 𝔛)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (hH : ∀ i z, H.weight i z = 1)

/-- Conjugation of smooth sections in the energy-section synonym. -/
def conjE (x : ComplexFibreLineEnergySection 𝔛 P A H) : ComplexFibreLineEnergySection 𝔛 P A H :=
  (complexFibreLineEnergySectionEquiv 𝔛 P A H).symm
    (conjSec h𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H x))

theorem conjE_add (x y : ComplexFibreLineEnergySection 𝔛 P A H) :
    conjE h𝔛 P A H (x + y) = conjE h𝔛 P A H x + conjE h𝔛 P A H y := by
  unfold conjE
  rw [map_add, conjSec_add, map_add]

theorem conjSec_smul (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    conjSec h𝔛 (a • f) = star a • conjSec h𝔛 f := by
  apply Subtype.ext; funext i z
  change star (a * f.val i z) = star a * star (f.val i z)
  rw [star_mul']

theorem conjE_smul (a : ℂ) (x : ComplexFibreLineEnergySection 𝔛 P A H) :
    conjE h𝔛 P A H (a • x) = (starRingEnd ℂ) a • conjE h𝔛 P A H x := by
  unfold conjE
  rw [map_smul, conjSec_smul, map_smul]
  rfl

include hH in
theorem norm_graphOfSmooth_conjE (x : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖graphOfSmoothLinear P A H (conjE h𝔛 P A H x)‖ = ‖graphOfSmoothLinear P A H x‖ := by
  have h1 := norm_sq_graphOfSmooth P A H (conjE h𝔛 P A H x)
  have h2 := norm_sq_graphOfSmooth P A H x
  rw [← graphOfSmoothLinear_apply] at h1 h2
  have e1 : complexFibreIntegratedDbarEnergy 𝔛 P H (conjE h𝔛 P A H x) =
      complexFibreIntegratedDbarEnergy 𝔛 P H x := dbarEnergy_conjSec h𝔛 P H hH x
  have e2 : complexFibreIntegratedScalarEnergy 𝔛 P A H (conjE h𝔛 P A H x) =
      complexFibreIntegratedScalarEnergy 𝔛 P A H x := scalarEnergy_conjSec h𝔛 P A H x
  rw [e1, e2, ← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

/-- The smooth conjugation into the completed graph (conjugate-linear). -/
def graphConjLin :
    ComplexFibreLineEnergySection 𝔛 P A H →ₛₗ[starRingEnd ℂ]
      complexFibreIntegratedGlobalGraph 𝔛 P A H where
  toFun x := graphOfSmoothLinear P A H (conjE h𝔛 P A H x)
  map_add' x y := by rw [conjE_add, map_add]
  map_smul' a x := by rw [conjE_smul, map_smul]

/-- **The conjugation `u ↦ ū` of the completed `∂̄`-graph.** -/
def graphConj :
    complexFibreIntegratedGlobalGraph 𝔛 P A H →SL[starRingEnd ℂ]
      complexFibreIntegratedGlobalGraph 𝔛 P A H :=
  (graphConjLin h𝔛 P A H).extendOfNorm (graphOfSmoothLinear P A H)

include hH in
theorem graphConj_ofSmooth (x : ComplexFibreLineEnergySection 𝔛 P A H) :
    graphConj h𝔛 P A H (graphOfSmoothLinear P A H x) =
      graphOfSmoothLinear P A H (conjE h𝔛 P A H x) :=
  LinearMap.extendOfNorm_eq (graphOfSmoothLinear_denseRange P A H)
    ⟨1, fun y => by
      change ‖graphOfSmoothLinear P A H (conjE h𝔛 P A H y)‖ ≤ _
      rw [norm_graphOfSmooth_conjE h𝔛 P A H hH, one_mul]⟩ x

include hH in
theorem norm_derivative_graphConj (u : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H (graphConj h𝔛 P A H u)‖ =
      ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H u‖ := by
  refine (graphOfSmoothLinear_denseRange P A H).induction_on u
    (isClosed_eq (continuous_norm.comp
      ((complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H).continuous.comp
        (graphConj h𝔛 P A H).continuous))
      (continuous_norm.comp (complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H).continuous))
    fun x => ?_
  rw [graphConj_ofSmooth h𝔛 P A H hH, graphOfSmoothLinear_apply, graphOfSmoothLinear_apply,
    complexFibreIntegratedGlobalGraphOfSmooth_derivative,
    complexFibreIntegratedGlobalGraphOfSmooth_derivative]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [complexFibreLineL2SmoothDbar_norm_sq, complexFibreLineL2SmoothDbar_norm_sq]
  exact dbarEnergy_conjSec h𝔛 P H hH x

include hH in
theorem norm_input_graphConj (u : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    ‖complexFibreIntegratedGlobalGraphInput 𝔛 P A H (graphConj h𝔛 P A H u)‖ =
      ‖complexFibreIntegratedGlobalGraphInput 𝔛 P A H u‖ := by
  refine (graphOfSmoothLinear_denseRange P A H).induction_on u
    (isClosed_eq (continuous_norm.comp
      ((complexFibreIntegratedGlobalGraphInput 𝔛 P A H).continuous.comp
        (graphConj h𝔛 P A H).continuous))
      (continuous_norm.comp (complexFibreIntegratedGlobalGraphInput 𝔛 P A H).continuous))
    fun x => ?_
  rw [graphConj_ofSmooth h𝔛 P A H hH, graphOfSmoothLinear_apply, graphOfSmoothLinear_apply,
    complexFibreIntegratedGlobalGraphOfSmooth_input,
    complexFibreIntegratedGlobalGraphOfSmooth_input]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [complexFibreLineL2Embedding_norm_sq, complexFibreLineL2Embedding_norm_sq]
  exact scalarEnergy_conjSec h𝔛 P A H x

theorem factor_neg (c : NeckCircle 𝔛) (hc : c.τ = 0) (n : ℤ) : c.factor (-n) = c.factor n := by
  unfold NeckCircle.factor
  rw [hc, add_zero, add_zero, ScalarCapMode.traceWeight_int_neg]

theorem traceCoord_conjSec (c : NeckCircle 𝔛) (hc : c.τ = 0)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (n : ℤ) :
    traceCoord c (conjSec h𝔛 f) n = star (traceCoord c f (-n)) := by
  unfold traceCoord
  have hco : complexFibreOriginalLineCoefficient 𝔛 (conjSec h𝔛 f) c.j =
      star ∘ complexFibreOriginalLineCoefficient 𝔛 f c.j := funext (coeff_conjSec h𝔛 f c.j)
  rw [hco, circleCoeff_star, star_mul', factor_neg c hc]
  congr 1
  exact (Complex.conj_ofReal _).symm

include hH in
/-- **The trace of `ū` on a twist-`0` circle**: `(γ ū)ₙ = conj (γ u)₋ₙ`. -/
theorem traceGraph_graphConj (c : NeckCircle 𝔛) (hc : c.τ = 0)
    (u : complexFibreIntegratedGlobalGraph 𝔛 P A H) :
    traceGraph c P A H (graphConj h𝔛 P A H u) = lpConj (traceGraph c P A H u) := by
  ext n
  refine (graphOfSmoothLinear_denseRange P A H).induction_on u
    (p := fun u => (traceGraph c P A H (graphConj h𝔛 P A H u) : ℤ → ℂ) n =
      (lpConj (traceGraph c P A H u) : ℤ → ℂ) n)
    (isClosed_eq ((lp_continuous_apply n).comp
        ((traceGraph c P A H).continuous.comp (graphConj h𝔛 P A H).continuous))
      (continuous_star.comp ((lp_continuous_apply (-n)).comp (traceGraph c P A H).continuous)))
    fun x => ?_
  simp only [lpConj_apply]
  rw [graphConj_ofSmooth h𝔛 P A H hH, graphOfSmoothLinear_apply, graphOfSmoothLinear_apply,
    traceGraph_ofSmooth, traceGraph_ofSmooth, traceSmooth_apply, traceSmooth_apply]
  exact traceCoord_conjSec h𝔛 c hc x n

/-! ### The form conjugation -/

include hH in
/-- **A form conjugation of the AtlasPort scalar form** for any trace intertwining the graph
conjugation with `traceConj`. -/
def atlasFormConj
    (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] TwoCircleTraceSpace)
    (hγ : Function.Surjective γ)
    (hγC : ∀ u, γ (Realify.up (graphConj h𝔛 P A H (Realify.down u))) = traceConj (γ u)) :
    FormConj (atlasClosedForm 𝔛 P A H γ hγ) where
  C u := Realify.up (graphConj h𝔛 P A H (Realify.down u))
  hq u := by
    change (atlasGraphData 𝔛 P A H).q _ _ = (atlasGraphData 𝔛 P A H).q _ _
    rw [GraphData.q_self, GraphData.q_self, Realify.down_up]
    change ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H _‖ ^ 2 =
      ‖complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H _‖ ^ 2
    rw [norm_derivative_graphConj h𝔛 P A H hH]
  hι u := by
    change ‖Realify.up (complexFibreIntegratedGlobalGraphInput 𝔛 P A H
      (Realify.down (Realify.up (graphConj h𝔛 P A H (Realify.down u)))))‖ =
      ‖Realify.up (complexFibreIntegratedGlobalGraphInput 𝔛 P A H (Realify.down u))‖
    rw [Realify.norm_up, Realify.norm_up, Realify.down_up, norm_input_graphConj h𝔛 P A H hH]
  hγ := hγC

include hH in
theorem neckTraceReal_graphConj (c : NeckCircle 𝔛) (hc : c.τ = 0)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    neckTraceReal c P A H (Realify.up (graphConj h𝔛 P A H (Realify.down u))) =
      circConj (neckTraceReal c P A H u) := by
  rw [neckTraceReal, Realify.map_apply, Realify.map_apply, Realify.down_up,
    traceGraph_graphConj h𝔛 P A H hH c hc]
  rfl

include hH in
theorem twoTrace_graphConj (T : TwoCircleCut 𝔛) (h₁ : T.c₁.τ = 0) (h₂ : T.c₂.τ = 0)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    twoTrace P A H T (Realify.up (graphConj h𝔛 P A H (Realify.down u))) =
      traceConj (twoTrace P A H T u) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (twoTrace P A H T _).fst = circConj (twoTrace P A H T u).fst
    rw [twoTrace_fst, twoTrace_fst, neckTraceReal_graphConj h𝔛 P A H hH T.c₁ h₁]
  · change (twoTrace P A H T _).snd = circConj (twoTrace P A H T u).snd
    rw [twoTrace_snd, twoTrace_snd, neckTraceReal_graphConj h𝔛 P A H hH T.c₂ h₂]

include hH in
theorem tcTrace_graphConj (T : TwoChartCut 𝔛) (h₁ : T.c₁.τ = 0) (h₂ : T.c₂.τ = 0)
    (u : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) :
    tcTrace P A H T (Realify.up (graphConj h𝔛 P A H (Realify.down u))) =
      traceConj (tcTrace P A H T u) := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · change (tcTrace P A H T _).fst = circConj (tcTrace P A H T u).fst
    rw [tcTrace_fst, tcTrace_fst, neckTraceReal_graphConj h𝔛 P A H hH T.c₁ h₁]
  · change (tcTrace P A H T _).snd = circConj (tcTrace P A H T u).snd
    rw [tcTrace_snd, tcTrace_snd, neckTraceReal_graphConj h𝔛 P A H hH T.c₂ h₂]

include hH in
/-- **Form conjugation of the two-circle form** at twist `0`. -/
def twoCircleFormConj (T : TwoCircleCut 𝔛) (h₁ : T.c₁.τ = 0) (h₂ : T.c₂.τ = 0) :
    FormConj (twoCircleClosedForm P A H T) :=
  atlasFormConj h𝔛 P A H hH (twoTrace P A H T) (twoTrace_surjective P A H T)
    (twoTrace_graphConj h𝔛 P A H hH T h₁ h₂)

include hH in
/-- **Form conjugation of the two-chart form** at twist `0`. -/
def twoChartFormConj (T : TwoChartCut 𝔛) (h₁ : T.c₁.τ = 0) (h₂ : T.c₂.τ = 0) :
    FormConj (twoChartClosedForm P A H T) :=
  atlasFormConj h𝔛 P A H hH (tcTrace P A H T) (tcTrace_surjective P A H T)
    (tcTrace_graphConj h𝔛 P A H hH T h₁ h₂)

end Graph

/-! ### The scalar fibre and capped forms -/

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.JoLu.ScalarForms
open scoped Manifold

section Fibre

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
  (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)

theorem plumbingLineAtlas_isScalar :
    IsScalarAtlas (plumbingLineAtlas B τ S hcharts hfirst hsecond A) := by
  unfold plumbingLineAtlas; exact scalarLineAtlas_isScalar _ _ _

/-- **The conjugation `u ↦ ū` of the scalar fibre form.** -/
def scalarFibreFormConj : FormConj (scalarFibreForm B τ S hcharts hfirst hsecond A h₁ h₁₂ h₂) :=
  twoCircleFormConj (plumbingLineAtlas_isScalar B τ S hcharts hfirst hsecond A)
    (plumbingPartition B τ S hcharts hfirst hsecond A)
    (flatScalarArea B τ S hcharts hfirst hsecond A)
    (plumbingUnitMetric B τ S hcharts hfirst hsecond A) (fun _ _ => rfl)
    (plumbingScalarTwoCircleCut B τ S hcharts hfirst hsecond A ρ₁ ρ₂ h₁ h₁₂ h₂) rfl rfl

end Fibre

section Capped

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (L : ℝ) {r₀ : ℝ} (hr₁ : Real.sqrt 2 * capRadius L < r₀) (hr₂ : r₀ < 1 / 4)

theorem baseLineAtlas_isScalar : IsScalarAtlas (CitedInputs.baseLineAtlas S hcharts A) := by
  unfold CitedInputs.baseLineAtlas; exact scalarLineAtlas_isScalar _ _ _

/-- **The conjugation `u ↦ ū` of the scalar capped form.** -/
def scalarCappedFormConj :
    FormConj (scalarCappedForm B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) :=
  twoChartFormConj (baseLineAtlas_isScalar S hcharts A) (CitedInputs.basePartition S hcharts A)
    (matchedScalarArea B S hcharts A e₁ e₂ he₁ he₂ L) (CitedInputs.baseUnitMetric S hcharts A)
    (fun _ _ => rfl) (matchedScalarCut B S hcharts A e₁ e₂ he₁ he₂ L hr₁ hr₂) rfl rfl

end Capped

end ArithCoh.Jorgenson.JoLu.ScalarConj
