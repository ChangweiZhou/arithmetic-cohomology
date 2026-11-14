module

public import RequestProject.Jorgenson.Gluing.OutsideHSLower
public import RequestProject.Jorgenson.Gluing.OutsideHSSection

/-!
# Upper bound for the outside DtN form by collar test sections (B6 / `hdd`, T1)

For a basis vector `b = twoVec (i, n, r)` of `TwoCircleTraceSpace` (circle `i`, mode `n`), the
Dirichlet principle for the outside piece `nsOutside` is tested on the explicit smooth section
`u = annDensitySection …` of a single twisted mode, supported in the neck annulus
`(r₁, ρ₂)` (circle 1) resp. `(a₂, r₂)` (circle 2, `a₂ = (ρ₁+ρ₂)/2`), with profile
`ψ(x) = c · β(x) e^{±κ(x − x₀)}` (`β` a smooth bump equal to `1` near the cut circle `x₀`).

* the trace of `u` is exactly `b` (`c = idxScalar r / √w`);
* its outside energy is its energy on the adjacent collar (`nsOutside_qt_supp₁/₂`), a single
  mode energy (`collar_qt_annDensitySection`), computed by the constant calibration
  (`modeEnergy_eq_const_right/left`): `¼ (κ ∓ ν)/w + ¼ ∫ |β'|² e^{…}/w`.

Main results (`M`, `R` independent of `μ, n, r`):
* `nsOutside_R_upper_fst`: `⟪R_out(μ) b_{(0,n,r)}, b⟫ ≤ π/2 · ((κ − ν) + ℓ₁ M² e^{−κR/2}) / w`;
* `nsOutside_R_upper_snd`: `⟪R_out(μ) b_{(1,n,r)}, b⟫ ≤ π/2 · ((κ + ν) + ℓ₂ M² e^{−κR/2}) / w`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory Metric
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The one-dimensional test profile -/

/-- The test profile `x ↦ c · β(x) e^{k(x − x₀)}`. -/
def testProf (cc : ℂ) (β : ℝ → ℝ) (k x₀ : ℝ) (y : ℝ) : ℂ :=
  cc * ((β y * Real.exp (k * (y - x₀)) : ℝ) : ℂ)

theorem contDiff_testProf (cc : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (k x₀ : ℝ) :
    ContDiff ℝ ∞ (testProf cc β k x₀) := by
  unfold testProf
  refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hβ.mul ?_))
  exact Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem hasDerivAt_testProf (cc : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (k x₀ y : ℝ) :
    HasDerivAt (testProf cc β k x₀)
      (cc * ((deriv β y * Real.exp (k * (y - x₀)) + β y * (Real.exp (k * (y - x₀)) * k) : ℝ) : ℂ))
      y := by
  have hβd : HasDerivAt β (deriv β y) y := (hβ.differentiable (by simp) y).hasDerivAt
  have he : HasDerivAt (fun y => Real.exp (k * (y - x₀))) (Real.exp (k * (y - x₀)) * k) y := by
    have := (((hasDerivAt_id y).sub_const x₀).const_mul k).exp
    simpa using this
  exact ((hβd.mul he).ofReal_comp).const_mul cc

theorem deriv_testProf_sub (cc : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (k x₀ y : ℝ) :
    deriv (testProf cc β k x₀) y - (k : ℂ) * testProf cc β k x₀ y =
      cc * ((deriv β y * Real.exp (k * (y - x₀)) : ℝ) : ℂ) := by
  rw [(hasDerivAt_testProf cc hβ k x₀ y).deriv, testProf]
  push_cast; ring

theorem norm_sq_testProf_diff (cc : ℂ) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (k x₀ y : ℝ) :
    ‖deriv (testProf cc β k x₀) y - (k : ℂ) * testProf cc β k x₀ y‖ ^ 2 =
      ‖cc‖ ^ 2 * (deriv β y ^ 2 * Real.exp (2 * k * (y - x₀))) := by
  rw [deriv_testProf_sub cc hβ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    mul_pow, ← Real.exp_nat_mul]
  push_cast; ring_nf

theorem testProf_eq_zero (cc : ℂ) {β : ℝ → ℝ} {k x₀ y : ℝ} (h : β y = 0) :
    testProf cc β k x₀ y = 0 := by
  simp [testProf, h]

theorem testProf_center (cc : ℂ) {β : ℝ → ℝ} {k x₀ : ℝ} (h : β x₀ = 1) :
    testProf cc β k x₀ x₀ = cc := by
  simp [testProf, h]

/-- The bump `β` with `β = 1` on `[x₀ − R/4, x₀ + R/4]`, `β = 0` off `(x₀ − R/2, x₀ + R/2)`. -/
def testBump (x₀ R : ℝ) (hR : 0 < R) : ContDiffBump x₀ :=
  ⟨R / 4, R / 2, by positivity, by linarith⟩

theorem testBump_zero {x₀ R : ℝ} (hR : 0 < R) {y : ℝ} (hy : R / 2 ≤ |y - x₀|) :
    (testBump x₀ R hR) y = 0 :=
  (testBump x₀ R hR).zero_of_le_dist (by rw [Real.dist_eq]; exact hy)

theorem testBump_center {x₀ R : ℝ} (hR : 0 < R) : (testBump x₀ R hR) x₀ = 1 :=
  (testBump x₀ R hR).one_of_mem_closedBall (mem_closedBall_self (by simp [testBump]; positivity))

theorem deriv_testBump_eq_zero {x₀ R : ℝ} (hR : 0 < R) {y : ℝ} (hy : |y - x₀| < R / 4) :
    deriv (testBump x₀ R hR) y = 0 := by
  have hev : (fun z => (testBump x₀ R hR) z) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
    have hb : ball x₀ (R / 4) ∈ 𝓝 y := isOpen_ball.mem_nhds (by rw [mem_ball, Real.dist_eq]; exact hy)
    filter_upwards [hb] with z hz
    exact (testBump x₀ R hR).one_of_mem_closedBall (ball_subset_closedBall hz)
  rw [hev.deriv_eq]; simp

theorem contDiff_testBump {x₀ R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (testBump x₀ R hR) :=
  (testBump x₀ R hR).contDiff

theorem norm_cc_sq (r : Bool) (w : ℝ) (hw : 0 < w) :
    ‖idxScalar r / (Real.sqrt w : ℂ)‖ ^ 2 = 1 / w := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt hw.le]
  cases r <;> simp [idxScalar]


/-! ### The NS fibre -/

open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Differentials
open scoped Manifold

section NSUpper

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
variable {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4)
variable {r₁ r₂ : ℝ} (k₁ : 4 * ‖τ.value‖ < r₁) (k₁₁ : r₁ < ρ₁) (k₂₂ : ρ₂ < r₂) (k₂ : r₂ < 1 / 4)

set_option maxHeartbeats 4000000 in
/-- **Outside energy of a section supported in `(r₁, ρ₂)`**: the energy of the collar `[r₁, ρ₁]`. -/
theorem nsOutside_qt_supp₁ (u : (ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)))
    (hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion r₁ ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0)
    (μ : ℝ) :
    (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      qVa (1 / 2) (Real.log (ρ₁ / r₁))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
        μ * mVa (1 / 2) (Real.log (ρ₁ / r₁))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂)
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) := by
  rw [nsOutside_qt_outRestr]
  have hsub := annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le (k₁₁.trans h₁₂) h₂.le
  have hcsub := closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts k₁.le
    (k₁₁.trans h₁₂) h₂.le
  have hsupp' : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ()) (annRegion r₁ ρ₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono (openAnnRegion_subset r₁ ρ₂) i h)
  have hq : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) =
      ∫ z, (annRegion r₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion r₁ ρ₂) hsub
      (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u
  have hm : ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      ∫ z, (annRegion r₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_scalarDensity_eq Pt _ _ _ _ (measurableSet_annRegion r₁ ρ₂) hsub
      (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u
  have sq := integral_annRegion_split k₁₁.le h₁₂.le le_rfl
    ((complexFibreLineDbarEnergyDensity_continuousOn _
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  have sm := integral_annRegion_split k₁₁.le h₁₂.le le_rfl
    ((complexFibreLineScalarEnergyDensity_continuousOn _
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  simp only [annRegion_self, Set.indicator_empty, integral_zero, add_zero] at sq sm
  have q1 := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u
  have m1 := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ k₁₁ (h₁₂.trans h₂) u
  have qA : (nsAnn τ h₁ h₁₂ h₂).q
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  have mA : (nsAnn τ h₁ h₁₂ h₂).m
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  linear_combination (hq + sq - qA - q1) + μ * (hm + sm - mA - m1)

set_option maxHeartbeats 4000000 in
/-- **Outside energy of a section supported in `(a, r₂)`, `ρ₁ ≤ a`**: the energy of the collar
`[ρ₂, r₂]`. -/
theorem nsOutside_qt_supp₂ {a : ℝ} (ha : ρ₁ ≤ a) (u : (ComplexFibreLineEnergySection (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) Pt
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)))
    (hsupp : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
        (Sum.inr ()) (openAnnRegion a r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0)
    (μ : ℝ) :
    (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).qt μ
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
        (nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
          (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      qVa (1 / 2) (Real.log (r₂ / ρ₂))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) +
        μ * mVa (1 / 2) (Real.log (r₂ / ρ₂))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
          (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂
            (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) := by
  rw [nsOutside_qt_outRestr]
  have hsub := annRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le (h₁₂.trans k₂₂) k₂.le
  have hcsub := closedAnnRegion_subset_target B τ S P e₁ e₂ he₁ he₂ hcharts h₁.le
    (h₁₂.trans k₂₂) k₂.le
  have hO : openAnnRegion a r₂ ⊆ annRegion ρ₁ r₂ := fun z hz =>
    ⟨lt_of_le_of_lt ha hz.1, (show ‖z‖ ≤ r₂ from le_of_lt hz.2)⟩
  have hsupp' : ∀ i z, z ∉ regionPull (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts)
      (Sum.inr ()) (annRegion ρ₁ r₂) i →
      complexFibreOriginalLineCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 ∧
      complexFibreOriginalLineDbarCoefficient _ (complexFibreLineEnergySectionEquiv _ _ _ _ u) i z = 0 :=
    fun i z hz => hsupp i z fun h => hz (regionPull_mono hO i h)
  have hq : (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).q
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u) =
      ∫ z, (annRegion ρ₁ r₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_dbarDensity_eq Pt _ _ _ (measurableSet_annRegion ρ₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).2)]
    exact atlasClosedForm_q_ofSmooth _ Pt _ _ _ _ u
  have hm : ‖(nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).ι
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)‖ ^ 2 =
      ∫ z, (annRegion ρ₁ r₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z := by
    rw [integral_region_scalarDensity_eq Pt _ _ _ _ (measurableSet_annRegion ρ₁ r₂) hsub
      (fun i z hz => (hsupp' i z hz).1)]
    exact atlasClosedForm_ι_ofSmooth _ Pt _ _ _ _ u
  have sq := integral_annRegion_split le_rfl h₁₂.le k₂₂.le
    ((complexFibreLineDbarEnergyDensity_continuousOn _
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  have sm := integral_annRegion_split le_rfl h₁₂.le k₂₂.le
    ((complexFibreLineScalarEnergyDensity_continuousOn _
      (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())).mono hcsub)
  simp only [annRegion_self, Set.indicator_empty, integral_zero, zero_add] at sq sm
  have q2 := annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u
  have m2 := annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (h₁.trans h₁₂) k₂₂ k₂ u
  have qA : (nsAnn τ h₁ h₁₂ h₂).q
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineDbarEnergyDensity _
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_q_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  have mA : (nsAnn τ h₁ h₁₂ h₂).m
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u))
      (annRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt u)) =
      ∫ z, (annRegion ρ₁ ρ₂).indicator (complexFibreLineScalarEnergyDensity _
        (flatFibreSpinArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (flatFibreSpinMetric B τ S P e₁ e₂ he₁ he₂ hcharts A)
        (complexFibreLineEnergySectionEquiv _ _ _ _ u) (Sum.inr ())) z :=
    annRestr_graph_m_eq B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ u
  linear_combination (hq + sq - qA - q2) + μ * (hm + sm - mA - m2)

set_option maxHeartbeats 2000000 in
/-- **The trace of the circle-1 test section** is the basis vector `b_{(0,n,r)}`. -/
theorem nsTrace_test₁ (n : ℤ) (r : Bool) (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (ρ₂ / r₁) - δ) → ψ n t = 0)
    (hc : ψ n (Real.log ρ₁ - Real.log r₁) =
      idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
    (hz : ψ n (Real.log ρ₂ - Real.log r₁) = 0) :
    (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ hψs hψ0)) = twoVec (0, n, r) := by
  have hw : (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ) ≠ 0 := sqrt_traceWeight_ne _ n
  refine twoCircle_ext ?_ ?_
  · rw [nsForm_γ_graph_fst, Realify.down_up]
    refine lp.ext (funext fun m => ?_)
    have e := down_twoComp_twoVec 0 (0, n, r) m
    simp only [twoComp, if_true] at e
    rw [e, traceSmooth_apply, traceCoord_eq_cylMode]
    change (Real.sqrt (traceWeight (m + 1 / 2)) : ℂ) * cylMode (1 / 2) (cylFrame (1 / 2)
      (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ hψs hψ0)) (Sum.inr ()))) m
        (Real.log ρ₁) = _
    rw [cylMode_cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂)
      h₂ {n} ψ hδ hψs hψ0 (log_ρ₁_mem τ h₁ h₁₂ h₂) m]
    by_cases hm : m = n
    · subst hm
      simp only [Finset.mem_singleton, eq_self_iff_true, true_and, if_true, hc]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hw
    · simp [hm]
  · rw [nsForm_γ_graph_snd, Realify.down_up]
    refine lp.ext (funext fun m => ?_)
    have e := down_twoComp_twoVec 1 (0, n, r) m
    simp only [twoComp, Fin.isValue, one_ne_zero, if_false] at e
    rw [e, traceSmooth_apply, traceCoord_eq_cylMode]
    change (Real.sqrt (traceWeight (m + 1 / 2)) : ℂ) * cylMode (1 / 2) (cylFrame (1 / 2)
      (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ hψs hψ0)) (Sum.inr ()))) m
        (Real.log ρ₂) = _
    rw [cylMode_cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂)
      h₂ {n} ψ hδ hψs hψ0 (log_ρ₂_mem τ h₁ h₁₂ h₂) m]
    by_cases hm : m = n
    · subst hm; simp [hz]
    · simp [hm]

set_option maxHeartbeats 2000000 in
/-- **The trace of the circle-2 test section** is the basis vector `b_{(1,n,r)}`. -/
theorem nsTrace_test₂ {a : ℝ} (ka : 4 * ‖τ.value‖ < a) (kab : a < r₂) (n : ℤ) (r : Bool)
    (ψ : ℤ → ℝ → ℂ) {δ : ℝ} (hδ : 0 < δ) (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ0 : ∀ n, ∀ t, t ∉ Ioo δ (Real.log (r₂ / a) - δ) → ψ n t = 0)
    (hz : ψ n (Real.log ρ₁ - Real.log a) = 0)
    (hc : ψ n (Real.log ρ₂ - Real.log a) =
      idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) :
    (nsForm B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).γ
        (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0)) = twoVec (1, n, r) := by
  have hw : (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ) ≠ 0 := sqrt_traceWeight_ne _ n
  refine twoCircle_ext ?_ ?_
  · rw [nsForm_γ_graph_fst, Realify.down_up]
    refine lp.ext (funext fun m => ?_)
    have e := down_twoComp_twoVec 0 (1, n, r) m
    simp only [twoComp, if_true, Fin.isValue, zero_ne_one, false_and, if_false] at e
    rw [e, traceSmooth_apply, traceCoord_eq_cylMode]
    change (Real.sqrt (traceWeight (m + 1 / 2)) : ℂ) * cylMode (1 / 2) (cylFrame (1 / 2)
      (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0)) (Sum.inr ()))) m
        (Real.log ρ₁) = _
    rw [cylMode_cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab
      k₂ {n} ψ hδ hψs hψ0 (log_ρ₁_mem τ h₁ h₁₂ h₂) m]
    by_cases hm : m = n
    · subst hm; simp [hz]
    · simp [hm]
  · rw [nsForm_γ_graph_snd, Realify.down_up]
    refine lp.ext (funext fun m => ?_)
    have e := down_twoComp_twoVec 1 (1, n, r) m
    simp only [twoComp, Fin.isValue, one_ne_zero, if_false, true_and] at e
    rw [e, traceSmooth_apply, traceCoord_eq_cylMode]
    change (Real.sqrt (traceWeight (m + 1 / 2)) : ℂ) * cylMode (1 / 2) (cylFrame (1 / 2)
      (chartRep _ (complexFibreLineEnergySectionEquiv _ _ _ _ (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0)) (Sum.inr ()))) m
        (Real.log ρ₂) = _
    rw [cylMode_cylFrame_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab
      k₂ {n} ψ hδ hψs hψ0 (log_ρ₂_mem τ h₁ h₁₂ h₂) m]
    by_cases hm : m = n
    · subst hm
      simp only [Finset.mem_singleton, eq_self_iff_true, true_and, if_true, hc]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ _ hw
    · simp [hm]

include k₁ k₁₁ in
set_option maxHeartbeats 8000000 in
/-- **Upper bound at circle 1** (collar `[r₁, ρ₁]`, Dirichlet test section). -/
theorem nsOutside_R_upper_fst :
    ∃ M R : ℝ, 0 < R ∧ ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (0, n, r)),
          twoVec (0, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) +
          Real.log (ρ₁ / r₁) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hr₁ : 0 < r₁ := by have := norm_nonneg τ.value; linarith
  have hρ₁ : 0 < ρ₁ := hr₁.trans k₁₁
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hx₀ : 0 < Real.log (ρ₁ / r₁) := annLength_pos τ k₁ k₁₁ (h₁₂.trans h₂)
  have hL₂ : 0 < Real.log (ρ₂ / ρ₁) := annLength_pos τ h₁ h₁₂ h₂
  have eq₁ : Real.log ρ₁ - Real.log r₁ = Real.log (ρ₁ / r₁) :=
    (Real.log_div hρ₁.ne' hr₁.ne').symm
  have eq₂ : Real.log ρ₂ - Real.log r₁ = Real.log (ρ₁ / r₁) + Real.log (ρ₂ / ρ₁) := by
    rw [Real.log_div hρ₁.ne' hr₁.ne', Real.log_div hρ₂.ne' hρ₁.ne']; ring
  have eL : Real.log (ρ₂ / r₁) = Real.log (ρ₁ / r₁) + Real.log (ρ₂ / ρ₁) := by
    rw [Real.log_div hρ₂.ne' hr₁.ne', ← eq₂]
  obtain ⟨R, hRdef⟩ : ∃ R, R = min (Real.log (ρ₁ / r₁)) (Real.log (ρ₂ / ρ₁)) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; exact lt_min hx₀ hL₂
  have hR1 : R ≤ Real.log (ρ₁ / r₁) := by rw [hRdef]; exact min_le_left _ _
  have hR2 : R ≤ Real.log (ρ₂ / ρ₁) := by rw [hRdef]; exact min_le_right _ _
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₁ / r₁)) hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.log (ρ₁ / r₁))).exists_bound_of_continuousOn
    ((hβ.continuous_deriv (by simp)).continuousOn)
  refine ⟨M, R, hR, fun μ hμ n r => ?_⟩
  have hwpos := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hκ := collarKappa_pos ((n : ℝ) + 1 / 2) hμ
  have hκ2 := collarKappa_sq ((n : ℝ) + 1 / 2) hμ.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ → ℝ → ℂ, ψ = fun _ => testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
      (testBump (Real.log (ρ₁ / r₁)) R hR) (collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₁ / r₁)) := ⟨_, rfl⟩
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by rw [hψ]; exact contDiff_testProf _ hβ _ _
  have hδ : (0 : ℝ) < R / 4 := by positivity
  have hψ0 : ∀ m, ∀ t, t ∉ Ioo (R / 4) (Real.log (ρ₂ / r₁) - R / 4) → ψ m t = 0 := by
    intro m t ht
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hc : ψ n (Real.log ρ₁ - Real.log r₁) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ, eq₁]; exact testProf_center _ (testBump_center hR)
  have hz : ψ n (Real.log ρ₂ - Real.log r₁) = 0 := by
    rw [hψ, eq₂]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [add_sub_cancel_left, abs_of_pos hL₂]; linarith
  have hγ := nsTrace_test₁ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ n r ψ hδ hψs hψ0
    hc hz
  have hle := (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).inner_R_le hμ
    (twoVec (0, n, r)) (w := nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ
          hψs hψ0))) hγ
  rw [nsOutside_qt_supp₁ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ _
    (annDensitySection_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ {n} ψ hδ
      hψs hψ0) μ,
    collar_qt_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt k₁ (k₁₁.trans h₁₂) h₂ k₁ k₁₁
      (h₁₂.trans h₂) hμ.le n ψ hδ hψs hψ0 (d := 0) (by ring)] at hle
  have hg : ∀ t ∈ Icc 0 (Real.log (ρ₁ / r₁)),
      HasDerivAt (fun x => ψ n (x + 0)) (deriv (ψ n) (t + 0)) t := by
    simp only [add_zero]; exact fun t _ => ((hψs n).differentiable (by simp) t).hasDerivAt
  have hg' : ContinuousOn (fun x => deriv (ψ n) (x + 0)) (Icc 0 (Real.log (ρ₁ / r₁))) := by
    simp only [add_zero]; exact ((hψs n).continuous_deriv (by simp)).continuousOn
  rw [modeEnergy_eq_const_right hx₀.le hκ2 hg hg'] at hle
  simp only [add_zero] at hle
  have v1 : ψ n (Real.log (ρ₁ / r₁)) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ]; exact testProf_center _ (testBump_center hR)
  have v0 : ψ n 0 = 0 := by
    rw [hψ]
    exact testProf_eq_zero _ (testBump_zero hR (by rw [zero_sub, abs_neg, abs_of_pos hx₀]; linarith))
  rw [v1, v0, norm_zero, norm_cc_sq r _ hwpos] at hle
  have hI : ∫ t in (0 : ℝ)..Real.log (ρ₁ / r₁), ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2 ≤
      Real.log (ρ₁ / r₁) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) := by
    have hcont : Continuous fun t => ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2 :=
      (((hψs n).continuous_deriv (by simp)).sub (continuous_const.mul (hψs n).continuous)).norm.pow 2
    refine (intervalIntegral.integral_mono_on (g := fun _ => 1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) hx₀.le
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun t ht => ?_).trans (le_of_eq ?_)
    · rw [hψ]
      simp only
      rw [norm_sq_testProf_diff _ hβ, norm_cc_sq r _ hwpos]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases htc : t ≤ Real.log (ρ₁ / r₁) - R / 4
      · have h1 : deriv (testBump (Real.log (ρ₁ / r₁)) R hR) t ^ 2 ≤ M ^ 2 := by
          have := hM t ht
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : Real.exp (2 * collarKappa ((n : ℝ) + 1 / 2) μ * (t - Real.log (ρ₁ / r₁))) ≤
            Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · have : deriv (testBump (Real.log (ρ₁ / r₁)) R hR) t = 0 :=
          deriv_testBump_eq_zero hR (by rw [abs_lt]; constructor <;> linarith [ht.2])
        rw [this]
        have : 0 ≤ M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := by positivity
        simpa using this
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine hle.trans ?_
  have hπ := Real.pi_pos
  calc 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) * (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * ∫ t in (0 : ℝ)..Real.log (ρ₁ / r₁), ‖deriv (ψ n) t - (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n t‖ ^ 2)
      ≤ 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ - ((n : ℝ) + 1 / 2)) *
          (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * (Real.log (ρ₁ / r₁) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
          (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))))) := by gcongr
    _ = _ := by field_simp; ring

include k₂₂ k₂ in
set_option maxHeartbeats 8000000 in
/-- **Upper bound at circle 2** (collar `[ρ₂, r₂]`, Dirichlet test section). -/
theorem nsOutside_R_upper_snd :
    ∃ M R : ℝ, 0 < R ∧ ∀ μ : ℝ, 0 < μ → ∀ (n : ℤ) (r : Bool),
      ⟪(nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R μ (twoVec (1, n, r)),
          twoVec (1, n, r)⟫_ℝ ≤
        π / 2 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) +
          Real.log (r₂ / ρ₂) * M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2))) /
          traceWeight ((n : ℝ) + 1 / 2) := by
  have hρ₁ : 0 < ρ₁ := by have := norm_nonneg τ.value; linarith
  have hρ₂ : 0 < ρ₂ := hρ₁.trans h₁₂
  have hr₂ : 0 < r₂ := hρ₂.trans k₂₂
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (ρ₁ + ρ₂) / 2 := ⟨_, rfl⟩
  have ka : 4 * ‖τ.value‖ < a := by rw [ha]; linarith
  have hρa : ρ₁ < a := by rw [ha]; linarith
  have haρ : a < ρ₂ := by rw [ha]; linarith
  have kab : a < r₂ := haρ.trans k₂₂
  have hapos : 0 < a := hρ₁.trans hρa
  have hx₀ : 0 < Real.log (ρ₂ / a) := Real.log_pos ((one_lt_div hapos).mpr haρ)
  have hℓ : 0 < Real.log (r₂ / ρ₂) := annLength_pos τ (h₁.trans h₁₂) k₂₂ k₂
  have eq₁ : Real.log ρ₁ - Real.log a < 0 := by
    have := Real.log_lt_log hρ₁ hρa; linarith
  have eq₂ : Real.log ρ₂ - Real.log a = Real.log (ρ₂ / a) :=
    (Real.log_div hρ₂.ne' hapos.ne').symm
  have eL : Real.log (r₂ / a) = Real.log (ρ₂ / a) + Real.log (r₂ / ρ₂) := by
    rw [Real.log_div hr₂.ne' hapos.ne', Real.log_div hρ₂.ne' hapos.ne',
      Real.log_div hr₂.ne' hρ₂.ne']; ring
  obtain ⟨R, hRdef⟩ : ∃ R, R = min (Real.log (ρ₂ / a)) (Real.log (r₂ / ρ₂)) := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; exact lt_min hx₀ hℓ
  have hR1 : R ≤ Real.log (ρ₂ / a) := by rw [hRdef]; exact min_le_left _ _
  have hR2 : R ≤ Real.log (r₂ / ρ₂) := by rw [hRdef]; exact min_le_right _ _
  have hβ := contDiff_testBump (x₀ := Real.log (ρ₂ / a)) hR
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := Real.log (ρ₂ / a))
    (b := Real.log (ρ₂ / a) + Real.log (r₂ / ρ₂))).exists_bound_of_continuousOn
    ((hβ.continuous_deriv (by simp)).continuousOn)
  refine ⟨M, R, hR, fun μ hμ n r => ?_⟩
  have hwpos := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hκ := collarKappa_pos ((n : ℝ) + 1 / 2) hμ
  have hκ2 := collarKappa_sq ((n : ℝ) + 1 / 2) hμ.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℤ → ℝ → ℂ, ψ = fun _ => testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
      (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)) := ⟨_, rfl⟩
  have hψs : ∀ m, ContDiff ℝ ∞ (ψ m) := fun m => by rw [hψ]; exact contDiff_testProf _ hβ _ _
  have hδ : (0 : ℝ) < R / 4 := by positivity
  have hψ0 : ∀ m, ∀ t, t ∉ Ioo (R / 4) (Real.log (r₂ / a) - R / 4) → ψ m t = 0 := by
    intro m t ht
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with ht | ht
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  have hz : ψ n (Real.log ρ₁ - Real.log a) = 0 := by
    rw [hψ]
    refine testProf_eq_zero _ (testBump_zero hR ?_)
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hc : ψ n (Real.log ρ₂ - Real.log a) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [hψ, eq₂]; exact testProf_center _ (testBump_center hR)
  have hγ := nsTrace_test₂ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂ ka kab n r ψ hδ hψs
    hψ0 hz hc
  have hle := (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).inner_R_le hμ
    (twoVec (1, n, r)) (w := nsOutRestr B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂
      (graphReal B τ S P e₁ e₂ he₁ he₂ hcharts A Pt
        (annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0))) hγ
  rw [nsOutside_qt_supp₂ B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂₂ k₂ hρa.le _
    (annDensitySection_supp B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ {n} ψ hδ hψs hψ0) μ,
    collar_qt_annDensitySection B τ S P e₁ e₂ he₁ he₂ hcharts A Pt ka kab k₂ (h₁.trans h₁₂) k₂₂
      k₂ hμ.le n ψ hδ hψs hψ0 (d := Real.log (ρ₂ / a)) eq₂.symm] at hle
  have hg : ∀ t ∈ Icc 0 (Real.log (r₂ / ρ₂)),
      HasDerivAt (fun x => ψ n (x + Real.log (ρ₂ / a))) (deriv (ψ n) (t + Real.log (ρ₂ / a))) t :=
    fun t _ => (((hψs n).differentiable (by simp) _).hasDerivAt).comp_add_const t _
  have hg' : ContinuousOn (fun x => deriv (ψ n) (x + Real.log (ρ₂ / a)))
      (Icc 0 (Real.log (r₂ / ρ₂))) :=
    (((hψs n).continuous_deriv (by simp)).comp (continuous_add_right _)).continuousOn
  rw [modeEnergy_eq_const_left hℓ.le hκ2 hg hg'] at hle
  have v1 : ψ n (0 + Real.log (ρ₂ / a)) = (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) := by
    rw [zero_add, hψ]; exact testProf_center _ (testBump_center hR)
  have v0 : ψ n (Real.log (r₂ / ρ₂) + Real.log (ρ₂ / a)) = 0 := by
    rw [hψ]
    exact testProf_eq_zero _ (testBump_zero hR (by rw [add_sub_cancel_right, abs_of_pos hℓ]; linarith))
  rw [v1, v0, norm_zero, norm_cc_sq r _ hwpos] at hle
  have hI : ∫ t in (0 : ℝ)..Real.log (r₂ / ρ₂), ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
        (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2 ≤
      Real.log (r₂ / ρ₂) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) := by
    have hcont : Continuous fun t => ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
        (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2 :=
      ((((hψs n).continuous_deriv (by simp)).comp (continuous_add_right _)).add
        (continuous_const.mul ((hψs n).continuous.comp (continuous_add_right _)))).norm.pow 2
    refine (intervalIntegral.integral_mono_on (g := fun _ => 1 / traceWeight ((n : ℝ) + 1 / 2) *
        (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))) hℓ.le
      (hcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      fun t ht => ?_).trans (le_of_eq ?_)
    · rw [hψ]
      simp only
      have e : deriv (testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)))
            (t + Real.log (ρ₂ / a)) + (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR)
              (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)) (t + Real.log (ρ₂ / a)) =
          deriv (testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ)) (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a)))
            (t + Real.log (ρ₂ / a)) - ((-collarKappa ((n : ℝ) + 1 / 2) μ : ℝ) : ℂ) * testProf (idxScalar r / (Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) : ℂ))
              (testBump (Real.log (ρ₂ / a)) R hR) (-collarKappa ((n : ℝ) + 1 / 2) μ) (Real.log (ρ₂ / a))
                (t + Real.log (ρ₂ / a)) := by push_cast; ring
      rw [e, norm_sq_testProf_diff _ hβ, norm_cc_sq r _ hwpos, add_sub_cancel_right]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases htc : R / 4 ≤ t
      · have h1 : deriv (testBump (Real.log (ρ₂ / a)) R hR) (t + Real.log (ρ₂ / a)) ^ 2 ≤
            M ^ 2 := by
          have := hM (t + Real.log (ρ₂ / a)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [Real.norm_eq_abs] at this
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have h2 : Real.exp (2 * -collarKappa ((n : ℝ) + 1 / 2) μ * t) ≤ Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      · have : deriv (testBump (Real.log (ρ₂ / a)) R hR) (t + Real.log (ρ₂ / a)) = 0 :=
          deriv_testBump_eq_zero hR (by
            rw [add_sub_cancel_right, abs_lt]; constructor <;> linarith [ht.1])
        rw [this]
        have : 0 ≤ M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)) := by positivity
        simpa using this
    · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  refine hle.trans ?_
  have hπ := Real.pi_pos
  calc 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) * (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * ∫ t in (0 : ℝ)..Real.log (r₂ / ρ₂), ‖deriv (ψ n) (t + Real.log (ρ₂ / a)) +
          (collarKappa ((n : ℝ) + 1 / 2) μ : ℂ) * ψ n (t + Real.log (ρ₂ / a))‖ ^ 2)
      ≤ 2 * π * (1 / 4 * ((collarKappa ((n : ℝ) + 1 / 2) μ + ((n : ℝ) + 1 / 2)) *
          (1 / traceWeight ((n : ℝ) + 1 / 2) - 0 ^ 2)) +
        1 / 4 * (Real.log (r₂ / ρ₂) * (1 / traceWeight ((n : ℝ) + 1 / 2) *
          (M ^ 2 * Real.exp (-(collarKappa ((n : ℝ) + 1 / 2) μ * R / 2)))))) := by gcongr
    _ = _ := by field_simp; ring

end NSUpper

end ArithCoh.Jorgenson.Gluing.CollarDtN
