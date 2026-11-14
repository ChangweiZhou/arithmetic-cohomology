module

public import RequestProject.Jorgenson.Gluing.SpectralResidualFibre
public import RequestProject.Jorgenson.Gluing.CappedHS

/-!
# Krein spectral inputs on two-chart cuts and the matched capped base (T6 prerequisite, task A)

`SpectralResidualFibre.twoCircle_kreinSpectralInputs` is stated for `twoCircleClosedForm`
(both circles in the same chart). The matched capped base is cut along two circles lying in the
two marked disks, i.e. in charts with **disjoint sources** (`CappedHS.TwoChartCut`). Here:

* `tcTrace_iStable`: the two-chart trace has `I`-stable kernel;
* **`exists_oneCircleTrace_small`**: for a circle `c`, a smooth section `f` and `ε > 0` there is a
  smooth section `g` with the same `c`-trace, `L²`-energy `≤ ε`, and **zero trace on every circle
  of a chart whose source is disjoint from that of `c`** (`g = ζ f` with `ζ` a thin radial cutoff
  around `c`, supported in the chart of `c`);
* **`twoChart_dirichletDense`**: `ι(ker γ)` is dense for every two-chart cut (`g = g₁ + g₂` with
  `gᵢ` from `exists_oneCircleTrace_small` for the two circles, `‖ι g‖ ≤ ‖ι g₁‖ + ‖ι g₂‖`);
* `twoChart_kreinSpectralInputs`: the hypothesis list `KreinSpectralInputs` on a two-chart cut,
  from Hilbert–Schmidt of the Poisson operator alone;
* **`matchedCapped_kreinSpectralInputs_uncond`**: the hypothesis list on the matched capped base,
  unconditionally (Hilbert–Schmidt from `matchedCapped_isHilbertSchmidt_P`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal ContDiff Topology Distributions
open Filter Set MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.HilbertSchmidt
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Archimedean.HeatZetaBridge
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

section TwoChart

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (T : TwoChartCut 𝔛)

/-- The two-chart trace has `I`-stable kernel. -/
theorem tcTrace_iStable : IStable (tcTrace P A H T) := by
  intro u hu
  have key : ∀ v, tcTrace P A H T v =
      ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
        CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace)
        (neckTraceReal T.c₁ P A H v, neckTraceReal T.c₂ P A H v) := fun v => rfl
  rw [key] at hu ⊢
  have hu' := (ContinuousLinearEquiv.map_eq_zero_iff _).1 hu
  rw [Prod.mk_eq_zero] at hu'
  have h1 : neckTraceReal T.c₁ P A H (Realify.up (Complex.I • Realify.down u)) = 0 :=
    iStable_map (traceGraph T.c₁ P A H) u hu'.1
  have h2 : neckTraceReal T.c₂ P A H (Realify.up (Complex.I • Realify.down u)) = 0 :=
    iStable_map (traceGraph T.c₂ P A H) u hu'.2
  rw [h1, h2]
  exact (ContinuousLinearEquiv.map_eq_zero_iff _).2 (Prod.mk_eq_zero.2 ⟨rfl, rfl⟩)

/-- **One circle: same trace, small energy, supported in the chart.** For a circle `c`, a smooth
section `f` and `ε > 0` there is a smooth section `g` with the same `c`-trace, energy `≤ ε`, and
zero trace on every circle `c'` whose chart source is disjoint from that of `c`. -/
theorem exists_oneCircleTrace_small (c : NeckCircle 𝔛) (f : ComplexFibreLineEnergySection 𝔛 P A H)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth c P A H g = traceSmooth c P A H f ∧
      (∀ c' : NeckCircle 𝔛, Disjoint (complexFibreLineFrameChart 𝔛 c.j).source
          (complexFibreLineFrameChart 𝔛 c'.j).source → traceSmooth c' P A H g = 0) ∧
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) ≤ ε := by
  classical
  set j := c.j with hj
  set F := complexFibreLineEnergySectionEquiv 𝔛 P A H f with hF
  set ρ := complexFibreLineScalarEnergyDensity 𝔛 A H F j with hρ
  have hsub₁ : annulus c.r₁ c.r₂ ⊆ (complexFibreLineFrameChart 𝔛 j).target := c.sub
  set K := annulus c.r₁ c.r₂ with hKdef
  have hK : IsCompact K := isCompact_annulus _ _
  have hKt : K ⊆ (complexFibreLineFrameChart 𝔛 j).target := hsub₁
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
  set r₁ := c.r₀ with hr₁
  have hr₁0 : 0 < r₁ := c.r₀_pos
  have l₁ := c.lt₁
  have l₂ := c.lt₂
  have lp₁ := c.pos
  set D := 8 * Real.pi * C * r₁ with hDdef
  have hD : 0 < D := by positivity
  set m₀ := min (r₁ - c.r₁) (c.r₂ - r₁)
  have hm₀ : 0 < m₀ := by simp only [m₀, lt_min_iff]; constructor <;> linarith
  set δ := min (m₀ / 2) (ε / D) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hm₀) (div_pos hε hD)
  have hδm : δ < m₀ := (min_le_left _ _).trans_lt (half_lt_self hm₀)
  have hδε : D * δ ≤ ε := by
    have := min_le_right (m₀ / 2) (ε / D)
    rw [le_div_iff₀ hD] at this; linarith
  have hm1 : m₀ ≤ r₁ - c.r₁ := min_le_left _ _
  have hm2 : m₀ ≤ c.r₂ - r₁ := min_le_right _ _
  set U₁ := openAnnRegion (r₁ - δ) (r₁ + δ) with hU₁
  have hU₁K : U₁ ⊆ K := by
    intro z hz
    have a1 : r₁ - δ < ‖z‖ := hz.1
    have a2 : ‖z‖ < r₁ + δ := hz.2
    exact ⟨by linarith, by linarith⟩
  obtain ⟨ζ, hs₁, hc₁, ht₁, he₁, hb₁⟩ := exists_radial_cutoff_unit (a := r₁ - δ) (b₁ := r₁)
    (b₂ := r₁) (c := r₁ + δ) (by linarith) (by linarith) le_rfl (by linarith)
  have hz₁ : ∀ z, z ∉ U₁ → ζ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ht₁ h)
  have hζt : tsupport ζ ⊆ (complexFibreLineFrameChart 𝔛 j).target := (ht₁.trans hU₁K).trans hKt
  have hζD := coe_chartCutoff 𝔛 j ζ hs₁ hc₁ hζt
  generalize chartCutoff 𝔛 j ζ hs₁ hc₁ hζt = ζD at hζD
  set G := cutSec 𝔛 F j ζD with hG
  have hsupp : ∀ i z, (complexFibreLineFrameChart 𝔛 i).symm z ∉
      (complexFibreLineFrameChart 𝔛 j).source →
        complexFibreOriginalLineCoefficient 𝔛 G i z = 0 := fun i z hjs =>
    (cutSec_supp 𝔛 F j ζD (R := (complexFibreLineFrameChart 𝔛 j).target)
      (by rw [hζD]; exact hζt) i z fun hm => hjs hm.1.2).1
  refine ⟨(complexFibreLineEnergySectionEquiv 𝔛 P A H).symm G, ?_, ?_, ?_⟩
  · refine traceSmooth_eq_of_coeff 𝔛 P A H c c rfl rfl _ _ fun θ => ?_
    rw [LinearEquiv.apply_symm_apply, hG, coeff_cutSec_self, hζD]
    have hn := norm_cyl_log c θ
    have e1 : ζ (cyl (Real.log c.r₀) θ) = 1 := (he₁ _ hn.ge hn.le).self_of_nhds
    simp only [e1, Complex.ofReal_one, one_mul]
    rfl
  · intro c' hd
    ext m
    rw [traceSmooth_apply]
    change (c'.factor m : ℂ) * circleCoeff c'.r₀ (complexFibreOriginalLineCoefficient 𝔛
      ((complexFibreLineEnergySectionEquiv 𝔛 P A H)
        ((complexFibreLineEnergySectionEquiv 𝔛 P A H).symm G)) c'.j) m = _
    rw [LinearEquiv.apply_symm_apply]
    have h0 : (fun θ => complexFibreOriginalLineCoefficient 𝔛 G c'.j
        (cyl (Real.log c'.r₀) θ)) = fun _ => 0 := by
      funext θ
      refine hsupp c'.j _ fun hmem => ?_
      exact hd.ne_of_mem hmem
        ((complexFibreLineFrameChart 𝔛 c'.j).map_target (c'.cyl_mem θ)) rfl
    rw [circleCoeff, h0, fourierCoeffOn_zero_fun, mul_zero]
    rfl
  · rw [LinearEquiv.apply_symm_apply]
    rw [complexFibreIntegratedScalarEnergy_eq_chart 𝔛 P A H G j
      (fun i z _ hjs => hsupp i z hjs)]
    have hpt : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z = ζ z ^ 2 * ρ z := by
      intro z
      simp only [hρ, complexFibreLineScalarEnergyDensity, hG, coeff_cutSec_self, hζD,
        Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    have hle : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z ≤
        C * U₁.indicator 1 z := by
      intro z
      rw [hpt]
      by_cases hz : z ∈ U₁
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
        have h1 : ζ z ^ 2 ≤ 1 := by nlinarith [hb₁ z]
        have h2 := hρC z (hU₁K hz)
        nlinarith [hρ0 z, hb₁ z]
      · rw [indicator_of_notMem hz, hz₁ z hz]; simp
    have hint : Integrable fun z => C * U₁.indicator (1 : ℂ → ℝ) z :=
      (integrable_indicator_one_openAnn _ _).const_mul C
    calc ∫ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z
        ≤ ∫ z, C * U₁.indicator (1 : ℂ → ℝ) z :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by
            rw [hpt]; exact mul_nonneg (sq_nonneg _) (hρ0 z)) hint (Eventually.of_forall hle)
      _ = C * volume.real U₁ := by
          rw [integral_const_mul, integral_indicator_one (measurableSet_openAnnRegion _ _)]
      _ ≤ D * δ := by
          rw [hU₁, volume_real_openAnnRegion (by linarith) (by linarith), hDdef]
          have : Real.pi * ((r₁ + δ) ^ 2 - (r₁ - δ) ^ 2) = 4 * Real.pi * r₁ * δ := by ring
          rw [this]
          nlinarith [Real.pi_pos]
      _ ≤ ε := hδε

/-- **`DirichletDense` for every two-chart cut of an AtlasPort surface.** -/
theorem twoChart_dirichletDense {s : ℝ} (hs : 0 < s) :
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
  have hnorm : ∀ (g : ComplexFibreLineEnergySection 𝔛 P A H) {ε : ℝ}, 0 < ε →
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) ≤ ε ^ 2 →
      ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
          Realify (ComplexFibreLineL2 𝔛 P A H))‖ ≤ ε := by
    intro g ε hε hE
    have h3 : ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
        Realify (ComplexFibreLineL2 𝔛 P A H))‖ ^ 2 ≤ ε ^ 2 := by
      rw [norm_up, complexFibreLineL2Embedding_norm_sq]; exact hE
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h3
  have key : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ = 0 := by
    intro f
    set x := ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ
    have hbound : ∀ ε : ℝ, 0 < ε → |x| ≤ ‖h‖ * (2 * ε) := by
      intro ε hε
      obtain ⟨g₁, h1₁, h2₁, hE₁⟩ := exists_oneCircleTrace_small P A H T.c₁ f (pow_pos hε 2)
      obtain ⟨g₂, h1₂, h2₂, hE₂⟩ := exists_oneCircleTrace_small P A H T.c₂ f (pow_pos hε 2)
      set g := g₁ + g₂
      have e1 : traceSmooth T.c₁ P A H g = traceSmooth T.c₁ P A H f := by
        rw [map_add, h1₁, h2₂ T.c₁ T.disj.symm, add_zero]
      have e2 : traceSmooth T.c₂ P A H g = traceSmooth T.c₂ P A H f := by
        rw [map_add, h2₁ T.c₂ T.disj, h1₂, zero_add]
      have hv : up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) -
          up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H g) ∈ S.V₀ := by
        change S.γ _ = 0
        rw [map_sub, sub_eq_zero, hγ f g e1 e2]
      have h0 := hperp _ hv
      rw [map_sub, inner_sub_right, sub_eq_zero, hι, hι] at h0
      have hadd : (up (complexFibreLineL2Embedding 𝔛 P A H g) :
          Realify (ComplexFibreLineL2 𝔛 P A H)) =
          up (complexFibreLineL2Embedding 𝔛 P A H g₁) +
            up (complexFibreLineL2Embedding 𝔛 P A H g₂) := by
        rw [map_add]; rfl
      have hn : ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
          Realify (ComplexFibreLineL2 𝔛 P A H))‖ ≤ 2 * ε := by
        rw [hadd]
        refine (norm_add_le _ _).trans ?_
        linarith [hnorm g₁ hε hE₁, hnorm g₂ hε hE₂]
      calc |x| = |⟪h, up (complexFibreLineL2Embedding 𝔛 P A H g)⟫_ℝ| := by rw [← h0]
        _ ≤ ‖h‖ * ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
            Realify (ComplexFibreLineL2 𝔛 P A H))‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖h‖ * (2 * ε) := mul_le_mul_of_nonneg_left hn (norm_nonneg _)
    have habs : |x| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      have hh := norm_nonneg h
      have := hbound (ε / (2 * (‖h‖ + 1))) (by positivity)
      have h4 : ‖h‖ * (2 * (ε / (2 * (‖h‖ + 1)))) ≤ ε := by
        rw [show ‖h‖ * (2 * (ε / (2 * (‖h‖ + 1)))) = ‖h‖ * ε / (‖h‖ + 1) by
          field_simp]
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    exact abs_nonpos_iff.1 habs
  have hd : DenseRange (fun f : ComplexFibreLineEnergySection 𝔛 P A H =>
      (up (complexFibreLineL2Embedding 𝔛 P A H f) : Realify (ComplexFibreLineL2 𝔛 P A H))) :=
    complexFibreLineL2Embedding_denseRange 𝔛 P A H
  have hall : ∀ y : Realify (ComplexFibreLineL2 𝔛 P A H), ⟪h, y⟫_ℝ = 0 := fun y =>
    hd.induction_on y (isClosed_eq (continuous_const.inner continuous_id) continuous_const) key
  exact inner_self_eq_zero.1 (hall h)

/-- A surface with a two-chart cut is nonempty. -/
theorem twoChartCut_nonempty (T : TwoChartCut 𝔛) : Nonempty 𝔐 :=
  ⟨(complexFibreLineFrameChart 𝔛 T.c₁.j).symm (cyl (Real.log T.c₁.r₀) 0)⟩

/-- **The hypothesis list on a two-chart cut of an AtlasPort surface**, from Hilbert–Schmidt of
the Poisson operator alone. -/
theorem twoChart_kreinSpectralInputs {s : ℝ} (hs : 0 < s)
    (hP : IsHilbertSchmidt ((twoChartClosedForm P A H T).toFormData s hs).poisson) :
    ∃ S : KreinSpectralInputs (twoChartClosedForm P A H T) s hs,
      ∀ t, 0 < t → spectralTrace S.ℓ t =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H) t := by
  haveI := twoChartCut_nonempty T
  haveI := atlas_infinite_index 𝔛 P A H
  exact atlas_exists_kreinSpectralInputs 𝔛 P A H (tcTrace P A H T) (tcTrace_surjective P A H T)
    (tcTrace_iStable P A H T) hs (twoChart_dirichletDense P A H T hs) hP

end TwoChart

section MatchedCapped

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open scoped Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) (S : FiniteHolAtlas X)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (A : AtlasMetric (baseMetricChart (X := X)))
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (P : SpinAtlas S) (L : ℝ) {r₀ : ℝ} (h₁ : Real.sqrt 2 * capRadius L < r₀) (h₂ : r₀ < 1 / 4)
  (Pt : ComplexFibreFiniteFramePartition (spinLineAtlas P))

/-- **The hypothesis list on the matched capped base, unconditionally**: for every `t > 0` there
is `KreinSpectralInputs` for the matched capped two-circle form at `t`, whose closed heat trace is
twice the AtlasPort heat trace. -/
theorem matchedCapped_kreinSpectralInputs_uncond {t : ℝ} (ht : 0 < t) :
    ∃ S' : KreinSpectralInputs
        (matchedCappedTwoCircleClosedForm B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt) t ht,
      ∀ u, 0 < u → spectralTrace S'.ℓ u =
        2 * spectralTrace (complexFibreIntegratedResolventBasisLaplacianEigenvalue
          (spinLineAtlas P) Pt (matchedCappedSpinArea B S hcharts A e₁ e₂ he₁ he₂ P L)
          (matchedCappedSpinMetric B S hcharts A e₁ e₂ he₁ he₂ P L)) u := by
  have hP := matchedCapped_isHilbertSchmidt_P B S hcharts A e₁ e₂ he₁ he₂ P L h₁ h₂ Pt ht
  rw [ClosedForm.P_of_pos _ ht] at hP
  exact twoChart_kreinSpectralInputs Pt _ _ _ ht hP

end MatchedCapped

end ArithCoh.Jorgenson.Gluing.SpectralInputs
