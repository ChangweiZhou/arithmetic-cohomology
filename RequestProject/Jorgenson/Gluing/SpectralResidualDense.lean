module

public import RequestProject.Jorgenson.Gluing.SpectralInputsFibre
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityModCut
public import RequestProject.Jorgenson.Gluing.CollarDtNOperatorNormalization

/-!
# Spectral residuals, part 2: `DirichletDense` for two-circle cuts (gluing route, T4 residual 1)

For a two-circle cut `T` of any AtlasPort surface, `ι(ker γ)` is dense in `L²`:

* `volume_real_openAnnRegion_le`: `vol {a < |z| < b} ≤ π (b² − a²)`;
* `exists_radial_cutoff_unit`: a radial cutoff as `exists_radial_cutoff`, with values in `[0,1]`;
* **`exists_sameTrace_small`**: for every smooth section `f` and `ε > 0` there is a smooth
  section `g` with the same traces on both circles and `L²`-energy `≤ ε`: `g = ζ f` (`cutSec`)
  with `ζ = ζ₁ + ζ₂`, `ζₖ = 1` near the circle `|z| = rₖ` and supported in the thin annulus
  `rₖ − δ < |z| < rₖ + δ`; by the chart collapse the energy is `∫ ζ² Aⱼ Hⱼ |Fⱼ|² ≤ 2 M (vol U₁ +
  vol U₂) ≤ 16 π M (r₁ + r₂) δ`;
* **`twoCircle_dirichletDense`**: if `h ⊥ ι(ker γ)`, then for smooth `f` and the `g` above,
  `ι(f) − ι(g) ∈ ι(ker γ)`, so `|⟪h, ι f⟫| ≤ ‖h‖ ‖ι g‖ ≤ ‖h‖ √ε`; hence `h ⊥ ι(smooth)`, which is
  dense, so `h = 0`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ENNReal ContDiff Topology Distributions
open Filter Set MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.SpectralInputs

/-! ### Thin annuli and unit cutoffs -/

theorem openAnnRegion_eq_diff (a b : ℝ) :
    openAnnRegion a b = ball (0 : ℂ) b \ closedBall 0 a := by
  ext z
  simp [openAnnRegion, mem_ball, mem_closedBall, dist_zero_right, and_comm]

theorem measurableSet_openAnnRegion (a b : ℝ) : MeasurableSet (openAnnRegion a b) := by
  rw [openAnnRegion_eq_diff]
  exact measurableSet_ball.diff measurableSet_closedBall

theorem volume_openAnnRegion_ne_top (a b : ℝ) : volume (openAnnRegion a b) ≠ (⊤ : ℝ≥0∞) := by
  rw [openAnnRegion_eq_diff]
  exact measure_ne_top_of_subset diff_subset (measure_ball_lt_top).ne

/-- `vol {a < |z| < b} = π (b² − a²)` for `0 ≤ a ≤ b`. -/
theorem volume_real_openAnnRegion {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (openAnnRegion a b) = Real.pi * (b ^ 2 - a ^ 2) := by
  have hb : 0 ≤ b := ha.trans hab
  rcases eq_or_lt_of_le hab with h | h
  · subst h
    have : openAnnRegion a a = ∅ := by
      ext z; simp only [openAnnRegion, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false,
        iff_false, not_and, not_lt]; exact fun h => h.le
    simp [this]
  rw [openAnnRegion_eq_diff, measureReal_diff (closedBall_subset_ball h) measurableSet_closedBall
    measure_ball_lt_top.ne]
  simp only [measureReal_def, Complex.volume_ball, Complex.volume_closedBall]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal ha, ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- **A unit radial cutoff**: `ζ ∈ [0,1]`, `= 1` near `b₁ ≤ |z| ≤ b₂`, supported in `a < |z| < c`. -/
theorem exists_radial_cutoff_unit {a b₁ b₂ c : ℝ} (ha : 0 < a) (hab : a < b₁) (hb : b₁ ≤ b₂)
    (hbc : b₂ < c) :
    ∃ ζ : ℂ → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ openAnnRegion a c ∧
      (∀ z : ℂ, b₁ ≤ ‖z‖ → ‖z‖ ≤ b₂ → ζ =ᶠ[𝓝 z] fun _ => 1) ∧ (∀ z, 0 ≤ ζ z ∧ ζ z ≤ 1) := by
  set m := (b₁ ^ 2 + b₂ ^ 2) / 2
  set w := (b₂ ^ 2 - b₁ ^ 2) / 2
  set d := min (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2) / 3
  have hb2 : b₁ ^ 2 ≤ b₂ ^ 2 := by gcongr; linarith
  have hw : 0 ≤ w := by simp only [w]; linarith
  have hd1 : 0 < b₁ ^ 2 - a ^ 2 := by nlinarith
  have hd2 : 0 < c ^ 2 - b₂ ^ 2 := by nlinarith
  have hd : 0 < d := by simp only [d]; positivity
  have hdA : 3 * d ≤ b₁ ^ 2 - a ^ 2 := by
    simp only [d]; linarith [min_le_left (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2)]
  have hdC : 3 * d ≤ c ^ 2 - b₂ ^ 2 := by
    simp only [d]; linarith [min_le_right (b₁ ^ 2 - a ^ 2) (c ^ 2 - b₂ ^ 2)]
  let φ : ContDiffBump m := ⟨w + d, w + 2 * d, by linarith, by linarith⟩
  have hrO : φ.rOut = w + 2 * d := rfl
  have hg : Continuous fun z : ℂ => ‖z‖ ^ 2 := continuous_norm.pow 2
  have hzero : ∀ z : ℂ, (‖z‖ ≤ a ∨ c ≤ ‖z‖) → φ (‖z‖ ^ 2) = 0 := by
    intro z hz
    refine Function.notMem_support.mp fun h => ?_
    rw [φ.support_eq, mem_ball, Real.dist_eq, abs_lt, hrO] at h
    have hn := norm_nonneg z
    rcases hz with hz | hz
    · have : ‖z‖ ^ 2 ≤ a ^ 2 := by gcongr
      simp only [m, w] at h; linarith [h.1]
    · have : c ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
      simp only [m, w] at h; linarith [h.2]
  refine ⟨fun z => φ (‖z‖ ^ 2), φ.contDiff.comp (contDiff_norm_sq ℝ), ?_, ?_, ?_,
    fun z => ⟨φ.nonneg, φ.le_one⟩⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) c) fun z hz => ?_
    rw [mem_closedBall, dist_zero_right, not_le] at hz
    exact hzero z (Or.inr hz.le)
  · have hcl : IsClosed {z : ℂ | dist (‖z‖ ^ 2) m ≤ w + 2 * d} :=
      isClosed_le (hg.dist continuous_const) continuous_const
    refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
    · have h' : ‖z‖ ^ 2 ∈ Function.support φ := hz
      rw [φ.support_eq, mem_ball, hrO] at h'
      exact h'.le
    · have hz' : dist (‖z‖ ^ 2) m ≤ w + 2 * d := hz
      rw [Real.dist_eq, abs_le] at hz'
      have hn := norm_nonneg z
      refine ⟨?_, ?_⟩
      · change a < ‖z‖
        by_contra hc; push_neg at hc
        have : ‖z‖ ^ 2 ≤ a ^ 2 := by gcongr
        simp only [m, w] at hz'; linarith [hz'.1]
      · change ‖z‖ < c
        by_contra hc; push_neg at hc
        have : c ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
        simp only [m, w] at hz'; linarith [hz'.2]
  · intro z h1 h2
    have hn := norm_nonneg z
    have hU : IsOpen {y : ℂ | dist (‖y‖ ^ 2) m < w + d} :=
      isOpen_lt (hg.dist continuous_const) continuous_const
    have hz : z ∈ {y : ℂ | dist (‖y‖ ^ 2) m < w + d} := by
      change dist (‖z‖ ^ 2) m < w + d
      have e1 : b₁ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; linarith
      have e2 : ‖z‖ ^ 2 ≤ b₂ ^ 2 := by gcongr
      rw [Real.dist_eq, abs_lt]; simp only [m, w]; constructor <;> linarith
    filter_upwards [hU.mem_nhds hz] with y hy
    exact φ.one_of_mem_closedBall (mem_closedBall.mpr (le_of_lt hy))

theorem integrable_indicator_one_openAnn (a b : ℝ) :
    Integrable ((openAnnRegion a b).indicator (1 : ℂ → ℝ)) :=
  (integrable_indicator_iff (measurableSet_openAnnRegion a b)).2
    (integrableOn_const (volume_openAnnRegion_ne_top a b))

/-! ### Same traces, small `L²` energy -/

section TwoCircle

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (T : TwoCircleCut 𝔛)

theorem scalarDensity_nonneg (F : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι)
    (z : ℂ) : 0 ≤ complexFibreLineScalarEnergyDensity 𝔛 A H F i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · exact mul_nonneg (A.positive i z hz).le
      (mul_nonneg (H.positive i z hz).le (Complex.normSq_nonneg _))
  · simp [complexFibreLineScalarEnergyDensity, complexFibreOriginalLineCoefficient, hz]

theorem norm_cyl_log (c : NeckCircle 𝔛) (θ : ℝ) : ‖cyl (Real.log c.r₀) θ‖ = c.r₀ := by
  rw [norm_cyl, Real.exp_log c.r₀_pos]

/-- **Same traces, small energy.** Every smooth section has, for every `ε > 0`, a smooth section
with the same traces on both circles of the cut and `L²`-energy `≤ ε`. -/
theorem exists_sameTrace_small (f : ComplexFibreLineEnergySection 𝔛 P A H) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth T.c₁ P A H g = traceSmooth T.c₁ P A H f ∧
      traceSmooth T.c₂ P A H g = traceSmooth T.c₂ P A H f ∧
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) ≤ ε := by
  classical
  set j := T.c₁.j with hj
  set F := complexFibreLineEnergySectionEquiv 𝔛 P A H f with hF
  set ρ := complexFibreLineScalarEnergyDensity 𝔛 A H F j with hρ
  have hsub₁ : annulus T.c₁.r₁ T.c₁.r₂ ⊆ (complexFibreLineFrameChart 𝔛 j).target := T.c₁.sub
  have hsub₂ : annulus T.c₂.r₁ T.c₂.r₂ ⊆ (complexFibreLineFrameChart 𝔛 j).target := by
    have := T.c₂.sub; rwa [T.same_chart] at this
  set K := annulus T.c₁.r₁ T.c₁.r₂ ∪ annulus T.c₂.r₁ T.c₂.r₂ with hKdef
  have hK : IsCompact K := (isCompact_annulus _ _).union (isCompact_annulus _ _)
  have hKt : K ⊆ (complexFibreLineFrameChart 𝔛 j).target := union_subset hsub₁ hsub₂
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
  set r₁ := T.c₁.r₀ with hr₁
  set r₂ := T.c₂.r₀ with hr₂
  have hr₁0 : 0 < r₁ := T.c₁.r₀_pos
  have hr₂0 : 0 < r₂ := T.c₂.r₀_pos
  have l₁ := T.c₁.lt₁
  have l₂ := T.c₁.lt₂
  have l₃ := T.c₂.lt₁
  have l₄ := T.c₂.lt₂
  have lsep := T.sep
  have lp₁ := T.c₁.pos
  have lp₂ := T.c₂.pos
  set D := 8 * Real.pi * C * (r₁ + r₂) with hDdef
  have hD : 0 < D := by positivity
  set m₀ := min (min (r₁ - T.c₁.r₁) (T.c₁.r₂ - r₁)) (min (r₂ - T.c₂.r₁) (T.c₂.r₂ - r₂))
  have hm₀ : 0 < m₀ := by
    simp only [m₀, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  set δ := min (m₀ / 2) (ε / D) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hm₀) (div_pos hε hD)
  have hδm : δ < m₀ := (min_le_left _ _).trans_lt (half_lt_self hm₀)
  have hδε : D * δ ≤ ε := by
    have := min_le_right (m₀ / 2) (ε / D)
    rw [le_div_iff₀ hD] at this; linarith
  have hm1 : m₀ ≤ r₁ - T.c₁.r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m₀ ≤ T.c₁.r₂ - r₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m₀ ≤ r₂ - T.c₂.r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m₀ ≤ T.c₂.r₂ - r₂ := (min_le_right _ _).trans (min_le_right _ _)
  set U₁ := openAnnRegion (r₁ - δ) (r₁ + δ) with hU₁
  set U₂ := openAnnRegion (r₂ - δ) (r₂ + δ) with hU₂
  have hU₁K : U₁ ⊆ K := by
    intro z hz
    have a1 : r₁ - δ < ‖z‖ := hz.1
    have a2 : ‖z‖ < r₁ + δ := hz.2
    exact Or.inl ⟨by linarith, by linarith⟩
  have hU₂K : U₂ ⊆ K := by
    intro z hz
    have a1 : r₂ - δ < ‖z‖ := hz.1
    have a2 : ‖z‖ < r₂ + δ := hz.2
    exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨ζ₁, hs₁, hc₁, ht₁, he₁, hb₁⟩ := exists_radial_cutoff_unit (a := r₁ - δ) (b₁ := r₁)
    (b₂ := r₁) (c := r₁ + δ) (by linarith) (by linarith) le_rfl (by linarith)
  obtain ⟨ζ₂, hs₂, hc₂, ht₂, he₂, hb₂⟩ := exists_radial_cutoff_unit (a := r₂ - δ) (b₁ := r₂)
    (b₂ := r₂) (c := r₂ + δ) (by linarith) (by linarith) le_rfl (by linarith)
  have hz₁ : ∀ z, z ∉ U₁ → ζ₁ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ht₁ h)
  have hz₂ : ∀ z, z ∉ U₂ → ζ₂ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (ht₂ h)
  set ζ : ℂ → ℝ := fun z => ζ₁ z + ζ₂ z with hζdef
  have hζs : ContDiff ℝ ∞ ζ := hs₁.add hs₂
  have hζc : HasCompactSupport ζ := hc₁.add hc₂
  have hζt : tsupport ζ ⊆ (complexFibreLineFrameChart 𝔛 j).target :=
    (tsupport_add (f := ζ₁) (g := ζ₂)).trans
      (union_subset ((ht₁.trans hU₁K).trans hKt) ((ht₂.trans hU₂K).trans hKt))
  have hζD := coe_chartCutoff 𝔛 j ζ hζs hζc hζt
  generalize chartCutoff 𝔛 j ζ hζs hζc hζt = ζD at hζD
  set G := cutSec 𝔛 F j ζD with hG
  refine ⟨(complexFibreLineEnergySectionEquiv 𝔛 P A H).symm G, ?_, ?_, ?_⟩
  · refine traceSmooth_eq_of_coeff 𝔛 P A H T.c₁ T.c₁ rfl rfl _ _ fun θ => ?_
    rw [LinearEquiv.apply_symm_apply, hG, coeff_cutSec_self, hζD]
    have hn := norm_cyl_log T.c₁ θ
    have e1 : ζ₁ (cyl (Real.log T.c₁.r₀) θ) = 1 := (he₁ _ hn.ge hn.le).self_of_nhds
    have e2 : ζ₂ (cyl (Real.log T.c₁.r₀) θ) = 0 := hz₂ _ fun h => by
      have a1 : r₂ - δ < ‖cyl (Real.log T.c₁.r₀) θ‖ := h.1
      rw [hn] at a1; linarith
    simp only [hζdef, e1, e2, add_zero, Complex.ofReal_one, one_mul]
    rfl
  · refine traceSmooth_eq_of_coeff 𝔛 P A H T.c₂ T.c₂ rfl rfl _ _ fun θ => ?_
    rw [LinearEquiv.apply_symm_apply, T.same_chart, hG, coeff_cutSec_self, hζD]
    have hn := norm_cyl_log T.c₂ θ
    have e2 : ζ₂ (cyl (Real.log T.c₂.r₀) θ) = 1 := (he₂ _ hn.ge hn.le).self_of_nhds
    have e1 : ζ₁ (cyl (Real.log T.c₂.r₀) θ) = 0 := hz₁ _ fun h => by
      have a1 : ‖cyl (Real.log T.c₂.r₀) θ‖ < r₁ + δ := h.2
      rw [hn] at a1; linarith
    simp only [hζdef, e1, e2, zero_add, Complex.ofReal_one, one_mul]
    rfl
  · rw [LinearEquiv.apply_symm_apply]
    have hsupp : ∀ i z, z ∈ (complexFibreLineFrameChart 𝔛 i).target →
        (complexFibreLineFrameChart 𝔛 i).symm z ∉ (complexFibreLineFrameChart 𝔛 j).source →
          complexFibreOriginalLineCoefficient 𝔛 G i z = 0 := fun i z _ hjs =>
      (cutSec_supp 𝔛 F j ζD (R := (complexFibreLineFrameChart 𝔛 j).target)
        (by rw [hζD]; exact hζt) i z fun hm => hjs hm.1.2).1
    rw [complexFibreIntegratedScalarEnergy_eq_chart 𝔛 P A H G j hsupp]
    have hpt : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z = ζ z ^ 2 * ρ z := by
      intro z
      simp only [hρ, complexFibreLineScalarEnergyDensity, hG, coeff_cutSec_self, hζD,
        Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    have hk : ∀ (ξ : ℂ → ℝ) (U : Set ℂ), (∀ z, 0 ≤ ξ z ∧ ξ z ≤ 1) → U ⊆ K →
        (∀ z, z ∉ U → ξ z = 0) → ∀ z, ξ z ^ 2 * ρ z ≤ C * U.indicator 1 z := by
      intro ξ U hb hUK hz0 z
      by_cases hz : z ∈ U
      · rw [indicator_of_mem hz, Pi.one_apply, mul_one]
        have h1 : ξ z ^ 2 ≤ 1 := by nlinarith [hb z]
        have h2 := hρC z (hUK hz)
        nlinarith [hρ0 z, hb z]
      · rw [indicator_of_notMem hz, hz0 z hz]; simp
    have hle : ∀ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z ≤
        2 * C * (U₁.indicator 1 z + U₂.indicator 1 z) := by
      intro z
      rw [hpt]
      have a1 := hk ζ₁ U₁ hb₁ hU₁K hz₁ z
      have a2 := hk ζ₂ U₂ hb₂ hU₂K hz₂ z
      have a3 : ζ z ^ 2 ≤ 2 * ζ₁ z ^ 2 + 2 * ζ₂ z ^ 2 := by
        show (ζ₁ z + ζ₂ z) ^ 2 ≤ _
        have := sq_nonneg (ζ₁ z - ζ₂ z)
        linarith [sq_nonneg (ζ₁ z - ζ₂ z), add_sq (ζ₁ z) (ζ₂ z), sub_sq (ζ₁ z) (ζ₂ z)]
      calc ζ z ^ 2 * ρ z ≤ (2 * ζ₁ z ^ 2 + 2 * ζ₂ z ^ 2) * ρ z :=
            mul_le_mul_of_nonneg_right a3 (hρ0 z)
        _ = 2 * (ζ₁ z ^ 2 * ρ z) + 2 * (ζ₂ z ^ 2 * ρ z) := by ring
        _ ≤ 2 * (C * U₁.indicator 1 z) + 2 * (C * U₂.indicator 1 z) := by linarith
        _ = 2 * C * (U₁.indicator 1 z + U₂.indicator 1 z) := by ring
    have hint : Integrable fun z => 2 * C * (U₁.indicator (1 : ℂ → ℝ) z +
        U₂.indicator (1 : ℂ → ℝ) z) :=
      ((integrable_indicator_one_openAnn _ _).add (integrable_indicator_one_openAnn _ _)).const_mul
        (2 * C)
    calc ∫ z, complexFibreLineScalarEnergyDensity 𝔛 A H G j z
        ≤ ∫ z, 2 * C * (U₁.indicator (1 : ℂ → ℝ) z + U₂.indicator (1 : ℂ → ℝ) z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => by
            rw [hpt]; exact mul_nonneg (sq_nonneg _) (hρ0 z)) hint (Eventually.of_forall hle)
      _ = 2 * C * (volume.real U₁ + volume.real U₂) := by
          rw [integral_const_mul, integral_add (integrable_indicator_one_openAnn _ _)
            (integrable_indicator_one_openAnn _ _),
            integral_indicator_one (measurableSet_openAnnRegion _ _),
            integral_indicator_one (measurableSet_openAnnRegion _ _)]
      _ = D * δ := by
          rw [hU₁, hU₂, volume_real_openAnnRegion (by linarith) (by linarith),
            volume_real_openAnnRegion (by linarith) (by linarith), hDdef]
          ring
      _ ≤ ε := hδε

/-- **`DirichletDense` for every two-circle cut of an AtlasPort surface.** -/
theorem twoCircle_dirichletDense {s : ℝ} (hs : 0 < s) :
    DirichletDense ((twoCircleClosedForm P A H T).toFormData s hs) := by
  intro h hperp
  set S := (twoCircleClosedForm P A H T).toFormData s hs with hS
  have hι : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      S.ι (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
        up (complexFibreLineL2Embedding 𝔛 P A H f) := fun f => rfl
  have hγ : ∀ f g : ComplexFibreLineEnergySection 𝔛 P A H,
      traceSmooth T.c₁ P A H g = traceSmooth T.c₁ P A H f →
      traceSmooth T.c₂ P A H g = traceSmooth T.c₂ P A H f →
      S.γ (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H g)) =
        S.γ (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) := by
    intro f g h1 h2
    change twoTrace P A H T _ = twoTrace P A H T _
    simp only [twoTrace, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      neckTraceReal_ofSmooth, h1, h2]
  have key : ∀ f : ComplexFibreLineEnergySection 𝔛 P A H,
      ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ = 0 := by
    intro f
    set x := ⟪h, up (complexFibreLineL2Embedding 𝔛 P A H f)⟫_ℝ
    have hbound : ∀ ε : ℝ, 0 < ε → |x| ≤ ‖h‖ * ε := by
      intro ε hε
      obtain ⟨g, h1, h2, hE⟩ := exists_sameTrace_small P A H T f (pow_pos hε 2)
      have hv : up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f) -
          up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H g) ∈ S.V₀ := by
        change S.γ _ = 0
        rw [map_sub, sub_eq_zero, hγ f g h1 h2]
      have h0 := hperp _ hv
      rw [map_sub, inner_sub_right, sub_eq_zero, hι, hι] at h0
      have hn : ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
          Realify (ComplexFibreLineL2 𝔛 P A H))‖ ≤ ε := by
        have h3 : ‖(up (complexFibreLineL2Embedding 𝔛 P A H g) :
            Realify (ComplexFibreLineL2 𝔛 P A H))‖ ^ 2 ≤ ε ^ 2 := by
          rw [norm_up, complexFibreLineL2Embedding_norm_sq]; exact hE
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 h3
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

end TwoCircle

end ArithCoh.Jorgenson.Gluing.SpectralInputs
