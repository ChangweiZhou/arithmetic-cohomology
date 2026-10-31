module

public import RequestProject.Jorgenson.Gluing.SpectralResidualDense
public import RequestProject.Jorgenson.Gluing.CappedHS

/-!
# Capped splittings, part 1: `DirichletDense` for two-chart cuts (T5, capped side)

The two-chart analogue of `twoCircle_dirichletDense` (`SpectralResidualDense`): for a cut along
two circles lying in two charts with **disjoint sources** (`TwoChartCut`, e.g. the capped base,
one circle in each marked disk), `ι(ker γ)` is dense in `L²`.

* `exists_circleTrace_small`: for one `NeckCircle c` and a smooth section `f`, a smooth section
  `g = ζ f` (`cutSec`, `ζ = 1` near `|z| = r₀`, supported in a thin annulus) with the same trace on
  `c`, coefficients vanishing off the source of the chart `c.j`, and `L²`-energy `≤ ε`;
* `traceSmooth_eq_zero_of_disjoint`: such a section has zero trace on any circle of a chart with
  disjoint source;
* **`twoChart_dirichletDense`**: `DirichletDense` for `twoChartClosedForm P A H T`;
* **`matchedCapped_dirichletDense`**: the matched capped base (`matchedCappedTwoCircleClosedForm`),
  and more generally `FlatTwoChartCut.form_dirichletDense` for every flat two-chart cut.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal ContDiff Topology Distributions
open Filter Set MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.SpectralInputs ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedSplit

section OneCircle

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- **Same trace on one circle, small energy, supported in the chart of the circle.** -/
theorem exists_circleTrace_small (c : NeckCircle 𝔛) (f : ComplexFibreLineEnergySection 𝔛 P A H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth c P A H g = traceSmooth c P A H f ∧
      (∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
        (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 c.j).source →
          complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H g)
            i z = 0) ∧
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) ≤ ε := by
  classical
  set j := c.j with hj
  set F := complexFibreLineEnergySectionEquiv 𝔛 P A H f with hF
  set ρ := complexFibreLineScalarEnergyDensity 𝔛 A H F j with hρ
  set K := annulus c.r₁ c.r₂ with hKdef
  have hK : IsCompact K := isCompact_annulus _ _
  have hKt : K ⊆ (complexFibreLineFrameChart 𝔛 j).target := c.sub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H F j).mono hKt)
  set C := |M| + 1 with hCdef
  have hC : 0 < C := by positivity
  have hρC : ∀ z ∈ K, ρ z ≤ C := fun z hz => by
    have h1 := hM z hz
    rw [Real.norm_eq_abs] at h1
    have h2 := le_abs_self (ρ z)
    have h3 := le_abs_self M
    linarith [abs_nonneg M]
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => scalarDensity_nonneg A H F j z
  set r := c.r₀ with hr
  have hr0 : 0 < r := c.r₀_pos
  have l₁ := c.lt₁
  have l₂ := c.lt₂
  have lp := c.pos
  set D := 4 * Real.pi * C * r with hDdef
  have hD : 0 < D := by positivity
  set m₀ := min (r - c.r₁) (c.r₂ - r)
  have hm₀ : 0 < m₀ := by
    simp only [m₀, lt_min_iff]; constructor <;> linarith
  set δ := min (m₀ / 2) (ε / D) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hm₀) (div_pos hε hD)
  have hδm : δ < m₀ := (min_le_left _ _).trans_lt (half_lt_self hm₀)
  have hδε : D * δ ≤ ε := by
    have := min_le_right (m₀ / 2) (ε / D)
    rw [le_div_iff₀ hD] at this; linarith
  have hm1 : m₀ ≤ r - c.r₁ := min_le_left _ _
  have hm2 : m₀ ≤ c.r₂ - r := min_le_right _ _
  set U := openAnnRegion (r - δ) (r + δ) with hU
  have hUK : U ⊆ K := by
    intro z hz
    have a1 : r - δ < ‖z‖ := hz.1
    have a2 : ‖z‖ < r + δ := hz.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ζ, hs, hc, ht, he, hb⟩ := exists_radial_cutoff_unit (a := r - δ) (b₁ := r)
    (b₂ := r) (c := r + δ) (by linarith) (by linarith) le_rfl (by linarith)
  have hz₁ : ∀ z, z ∉ U → ζ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ht h)
  have hζt : tsupport ζ ⊆ (complexFibreLineFrameChart 𝔛 j).target := (ht.trans hUK).trans hKt
  have hζD := coe_chartCutoff 𝔛 j ζ hs hc hζt
  generalize chartCutoff 𝔛 j ζ hs hc hζt = ζD at hζD
  set G := cutSec 𝔛 F j ζD with hG
  have hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
      (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 j).source →
        complexFibreOriginalLineCoefficient 𝔛 G i z = 0 := fun i z _ hjs =>
    (cutSec_supp 𝔛 F j ζD (R := (complexFibreLineFrameChart 𝔛 j).target)
      (by rw [hζD]; exact hζt) i z fun hm => hjs hm.1.2).1
  refine ⟨(complexFibreLineEnergySectionEquiv 𝔛 P A H).symm G, ?_, ?_, ?_⟩
  · refine traceSmooth_eq_of_coeff 𝔛 P A H c c rfl rfl _ _ fun θ => ?_
    rw [LinearEquiv.apply_symm_apply, hG, coeff_cutSec_self, hζD]
    have hn := norm_cyl_log c θ
    have e1 : ζ (cyl (Real.log c.r₀) θ) = 1 := (he _ hn.ge hn.le).self_of_nhds
    simp only [e1, Complex.ofReal_one, one_mul]
    rfl
  · intro i z hz hjs
    rw [LinearEquiv.apply_symm_apply]
    exact hsupp i z hz hjs
  · rw [LinearEquiv.apply_symm_apply]
    rw [complexFibreIntegratedScalarEnergy_eq_chart 𝔛 P A H G j hsupp]
    have hpt : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z = ζ z ^ 2 * ρ z := by
      intro z
      simp only [hρ, complexFibreLineScalarEnergyDensity, hG, coeff_cutSec_self, hζD,
        Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    have hle : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z ≤ C * U.indicator 1 z := by
      intro z
      rw [hpt]
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
        have h1 : ζ z ^ 2 ≤ 1 := by nlinarith [hb z]
        have h2 := hρC z (hUK hz)
        nlinarith [hρ0 z, hb z]
      · rw [indicator_of_notMem hz, hz₁ z hz]; simp
    have hint : Integrable fun z => C * U.indicator (1 : ℂ → ℝ) z :=
      (integrable_indicator_one_openAnn _ _).const_mul C
    calc ∫ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z
        ≤ ∫ z, C * U.indicator (1 : ℂ → ℝ) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by
            rw [hpt]; exact mul_nonneg (sq_nonneg _) (hρ0 z)) hint (Eventually.of_forall hle)
      _ = C * volume.real U := by
          rw [integral_const_mul, integral_indicator_one (measurableSet_openAnnRegion _ _)]
      _ = D * δ := by
          rw [hU, volume_real_openAnnRegion (by linarith) (by linarith), hDdef]
          ring
      _ ≤ ε := hδε

/-- A section whose coefficients vanish off the source of chart `j` has zero trace on every
circle of a chart with source disjoint from that of `j`. -/
theorem traceSmooth_eq_zero_of_disjoint (c : NeckCircle 𝔛) {j : 𝔛.ι}
    (hd : Disjoint (complexFibreLineFrameChart 𝔛 j).source
      (complexFibreLineFrameChart 𝔛 c.j).source)
    (g : ComplexFibreLineEnergySection 𝔛 P A H)
    (hg : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
        (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 j).source →
          complexFibreOriginalLineCoefficient 𝔛 (complexFibreLineEnergySectionEquiv 𝔛 P A H g)
            i z = 0) :
    traceSmooth c P A H g = 0 := by
  ext m
  rw [traceSmooth_apply]
  change (c.factor m : ℂ) * circleCoeff c.r₀ (complexFibreOriginalLineCoefficient 𝔛
    (complexFibreLineEnergySectionEquiv 𝔛 P A H g) c.j) m = 0
  have h0 : (fun θ => complexFibreOriginalLineCoefficient 𝔛
      (complexFibreLineEnergySectionEquiv 𝔛 P A H g) c.j (cyl (Real.log c.r₀) θ)) =
      fun _ => 0 := by
    funext θ
    refine hg c.j _ (c.cyl_mem θ) fun hs => ?_
    exact hd.ne_of_mem hs ((complexFibreLineFrameChart 𝔛 c.j).map_target (c.cyl_mem θ)) rfl
  rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]

/-- **Same traces on a two-chart cut, small `L²` norm.** -/
theorem exists_twoChartTrace_small (T : TwoChartCut 𝔛)
    (f : ComplexFibreLineEnergySection 𝔛 P A H) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth T.c₁ P A H g = traceSmooth T.c₁ P A H f ∧
      traceSmooth T.c₂ P A H g = traceSmooth T.c₂ P A H f ∧
      ‖complexFibreLineL2Embedding 𝔛 P A H g‖ ≤ ε := by
  have hε2 : 0 < (ε / 2) ^ 2 := by positivity
  obtain ⟨g₁, t₁, s₁, e₁⟩ := exists_circleTrace_small P A H T.c₁ f hε2
  obtain ⟨g₂, t₂, s₂, e₂⟩ := exists_circleTrace_small P A H T.c₂ f hε2
  have z₁ := traceSmooth_eq_zero_of_disjoint P A H T.c₂ T.disj g₁ s₁
  have z₂ := traceSmooth_eq_zero_of_disjoint P A H T.c₁ T.disj.symm g₂ s₂
  have hn : ∀ g : ComplexFibreLineEnergySection 𝔛 P A H,
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) ≤ (ε / 2) ^ 2 →
      ‖complexFibreLineL2Embedding 𝔛 P A H g‖ ≤ ε / 2 := fun g hg => by
    have h3 : ‖complexFibreLineL2Embedding 𝔛 P A H g‖ ^ 2 ≤ (ε / 2) ^ 2 := by
      rw [complexFibreLineL2Embedding_norm_sq]; exact hg
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  refine ⟨g₁ + g₂, ?_, ?_, ?_⟩
  · rw [map_add, t₁, z₂, add_zero]
  · rw [map_add, t₂, z₁, zero_add]
  · rw [map_add]
    calc _ ≤ ‖complexFibreLineL2Embedding 𝔛 P A H g₁‖ +
          ‖complexFibreLineL2Embedding 𝔛 P A H g₂‖ := norm_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hn g₁ e₁) (hn g₂ e₂)
      _ = ε := by ring

/-- **`DirichletDense` for every two-chart cut of an AtlasPort surface.** -/
theorem twoChart_dirichletDense (T : TwoChartCut 𝔛) {s : ℝ} (hs : 0 < s) :
    DirichletDense ((twoChartClosedForm P A H T).toFormData s hs) := by
  intro h hperp
  set S := (twoChartClosedForm P A H T).toFormData s hs with hS
  have hι : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      S.ι (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
        up (complexFibreLineL2Embedding 𝔛 P A H f) := fun f => rfl
  have hγ : ∀ f g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth T.c₁ P A H g = traceSmooth T.c₁ P A H f →
      traceSmooth T.c₂ P A H g = traceSmooth T.c₂ P A H f →
      S.γ (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H g)) =
        S.γ (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) := by
    intro f g h1 h2
    change tcTrace P A H T _ = tcTrace P A H T _
    simp only [tcTrace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      neckTraceReal_ofSmooth, h1, h2]
  have key : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ = 0 := by
    intro f
    set x := ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ
    have hbound : ∀ ε : ℝ, 0 < ε → |x| ≤ ‖h‖ * ε := by
      intro ε hε
      obtain ⟨g, h1, h2, hE⟩ := exists_twoChartTrace_small P A H T f hε
      have hv : up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) -
          up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H g) ∈ S.V₀ := by
        change S.γ _ = 0
        rw [map_sub, sub_eq_zero, hγ f g h1 h2]
      have h0 := hperp _ hv
      rw [map_sub, inner_sub_right, sub_eq_zero, hι, hι] at h0
      have hn : ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
          Realify (ComplexFibreLineL2 𝔛 P A H))‖ ≤ ε := by
        rw [norm_up]; exact hE
      calc |x| = |⟪h, up (complexFibreLineL2Embedding 𝔛 P A H g)⟫_ℝ| := by rw [← h0]
        _ ≤ ‖h‖ * ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
            Realify (ComplexFibreLineL2 𝔛 P A H))‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * ε := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    have habs : |x| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have hh := norm_nonneg h
      have := hbound (ε / (‖h‖ + 1)) (by positivity)
      have h4 : ‖h‖ * (ε / (‖h‖ + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact abs_nonpos_iff.1 habs
  have hd : DenseRange (fun f : ComplexFibreLineEnergySection 𝔛 P A H =>
      (up (complexFibreLineL2Embedding 𝔛 P A H f) : Realify (ComplexFibreLineL2 𝔛 P A H))) :=
    complexFibreLineL2Embedding_denseRange 𝔛 P A H
  have hall : ∀ y : Realify (ComplexFibreLineL2 𝔛 P A H), ⟪h, y⟫_ℝ = 0 := fun y =>
    hd.induction_on y (isClosed_eq (continuous_const.inner continuous_id) continuous_const) key
  exact inner_self_eq_zero.1 (hall h)

/-- `DirichletDense` for the form of every flat two-chart cut. -/
theorem FlatTwoChartCut.form_dirichletDense (D : FlatTwoChartCut A H) {s : ℝ} (hs : 0 < s) :
    DirichletDense ((D.form P).toFormData s hs) :=
  twoChart_dirichletDense P A H D.toCut hs

end OneCircle

section Matched

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)
  (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **`DirichletDense` on the matched capped base** (cut `|z| = r₀` in both marked disks). -/
theorem matchedCapped_dirichletDense {s : ℝ} (hs : 0 < s) :
    DirichletDense ((matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂
      Pt).toFormData s hs) :=
  FlatTwoChartCut.form_dirichletDense Pt _ _ _ hs

end Matched

end ArithCoh.Jorgenson.Gluing.CappedSplit
