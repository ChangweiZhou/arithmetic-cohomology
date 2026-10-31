import FaltingsArakelovVolumeC0Bound

/-! # MJR (2), part 1: the frozen-chart parametrix

Route (b) of rr/FaltingsArakelovVolumeJointRegularity.lean, localized. Fix a point `q₀`, its
canonical chart `φ₀` with `a₀ = φ₀ q₀`, a radius `ρ` with `closedBall a₀ (4ρ)` in the chart
target, and ONE cutoff `χ₀` (independent of the pole) equal to `1` near `closedBall a₀ (2ρ)`.
For `b ∈ ball a₀ ρ` (the coordinate of a pole `q` near `q₀`):
* `arakelovJRPotential q₀ b = ext(-χ₀ log|z - b|)`: the frozen parametrix;
* `arakelovJRResidual A q₀ b = ext((2π A)⁻¹ R(χ₀, b))`: its Faltings Laplacian off the pole
  (`arakelovJRPotential_germ_laplacian`).
Both are jointly continuous in `(q, p)` (off the diagonal for the potential), because the
cutoff does not move with the pole: `arakelovJRResidual_continuousAt`,
`arakelovJRPotential_continuousAt`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set Metric
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ContDiff Distributions
namespace ArithCoh.Faltings.RiemannRochConstruction

section Surface
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovJR1PointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovJR1PointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovJR1PointBorelSpace :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
local instance arakelovJR1PointT2 :
    T2Space (ComplexRationalPoint C σ) := complexRationalPoint_t2Space C σ

local notation "Pt" => ComplexRationalPoint C σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ι[" q "]" => complexFibreCanonicalUnitFrameChart C σ q
local notation "φ[" q "]" => complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)
local notation "Ω[" q "]" => complexFibreLineFrameTarget C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)

theorem arakelovJR_mem_source (q : Pt) : q ∈ (φ[q]).source :=
  complexFibreLineFrameChart_mem_source C σ hSmooth O _

theorem arakelovJR_exists_radius (q₀ : Pt) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall ((φ[q₀]) q₀) (4 * ρ) ⊆ (φ[q₀]).target := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (φ[q₀]).open_target _
    ((φ[q₀]).map_source (arakelovJR_mem_source C σ hSmooth q₀))
  exact ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩

/-- The frozen radius at `q₀`. -/
def arakelovJRRadius (q₀ : Pt) : ℝ := Classical.choose (arakelovJR_exists_radius C σ hSmooth q₀)

local notation "ρ[" q "]" => arakelovJRRadius C σ hSmooth q
local notation "a[" q "]" => (complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ q)) q

theorem arakelovJRRadius_pos (q₀ : Pt) : 0 < ρ[q₀] :=
  (Classical.choose_spec (arakelovJR_exists_radius C σ hSmooth q₀)).1

theorem arakelovJRRadius_subset (q₀ : Pt) : closedBall a[q₀] (4 * ρ[q₀]) ⊆ (φ[q₀]).target :=
  (Classical.choose_spec (arakelovJR_exists_radius C σ hSmooth q₀)).2

theorem arakelovJR_closedBall_two_subset (q₀ : Pt) :
    closedBall a[q₀] (2 * ρ[q₀]) ⊆ (Ω[q₀] : Set ℂ) :=
  (closedBall_subset_closedBall (by linarith [arakelovJRRadius_pos C σ hSmooth q₀])).trans
    (arakelovJRRadius_subset C σ hSmooth q₀)

/-- **The frozen cutoff**: one near `closedBall a₀ (2ρ)`, supported in the chart. -/
def arakelovJRCutoff (q₀ : Pt) : 𝓓(Ω[q₀], ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff Ω[q₀] (closedBall a[q₀] (2 * ρ[q₀])) (isCompact_closedBall _ _)
      (arakelovJR_closedBall_two_subset C σ hSmooth q₀))

local notation "χ[" q "]" => arakelovJRCutoff C σ hSmooth q

theorem arakelovJRCutoff_eventuallyEq_one (q₀ : Pt) {z : ℂ}
    (hz : z ∈ closedBall a[q₀] (2 * ρ[q₀])) :
    (χ[q₀] : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 1 := by
  have h := (chartCompactTargetCutoff_eq_one_nhds Ω[q₀] (closedBall a[q₀] (2 * ρ[q₀]))
    (isCompact_closedBall _ _) (arakelovJR_closedBall_two_subset C σ hSmooth q₀)).filter_mono
    (nhds_le_nhdsSet hz)
  filter_upwards [h] with w hw
  change (chartCompactTargetCutoff Ω[q₀] (closedBall a[q₀] (2 * ρ[q₀]))
    (isCompact_closedBall _ _) (arakelovJR_closedBall_two_subset C σ hSmooth q₀) w : ℂ) = 1
  rw [hw, Complex.ofReal_one]

theorem arakelovJRCutoff_eq_one (q₀ : Pt) {z : ℂ} (hz : z ∈ closedBall a[q₀] (2 * ρ[q₀])) :
    χ[q₀] z = 1 :=
  (arakelovJRCutoff_eventuallyEq_one C σ hSmooth q₀ hz).self_of_nhds

/-- The chart parametrix `-χ₀(z) log|z - b|`. -/
def arakelovJRChartPotential (q₀ : Pt) (b z : ℂ) : ℂ := -(χ[q₀] z * chartLogNormAt b z)

/-- **The frozen parametrix** with pole coordinate `b`. -/
def arakelovJRPotential (q₀ : Pt) (b : ℂ) : Pt → ℂ :=
  complexFibreBorelChartExtension C σ hSmooth O ι[q₀] (arakelovJRChartPotential C σ hSmooth q₀ b)

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The chart residual `(2π A)⁻¹ R(χ₀, b)`. -/
def arakelovJRChartResidual (q₀ : Pt) (b z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * (A.weight ι[q₀] z : ℂ)⁻¹ * chartLogResidual χ[q₀] b z

/-- **The frozen residual**: the Faltings Laplacian of the frozen parametrix off its pole. -/
def arakelovJRResidual (q₀ : Pt) (b : ℂ) : Pt → ℂ :=
  complexFibreBorelChartExtension C σ hSmooth O ι[q₀] (arakelovJRChartResidual C σ hSmooth A q₀ b)

/-- The compact chart support of the cutoff, on the surface. -/
def arakelovJRCompact (q₀ : Pt) : Set Pt := (φ[q₀]).symm '' tsupport (χ[q₀] : ℂ → ℂ)

theorem arakelovJRCompact_isCompact (q₀ : Pt) : IsCompact (arakelovJRCompact C σ hSmooth q₀) :=
  (χ[q₀]).hasCompactSupport.image_of_continuousOn
    ((φ[q₀]).continuousOn_symm.mono (χ[q₀]).tsupport_subset)

theorem arakelovJR_notMem_tsupport_of_notMem_compact (q₀ : Pt) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth q₀) (hs : p ∈ (φ[q₀]).source) :
    (φ[q₀]) p ∉ tsupport (χ[q₀] : ℂ → ℂ) := fun h =>
  hp ⟨_, h, (φ[q₀]).left_inv hs⟩

theorem arakelovJRPotential_eq_zero_off_compact (q₀ : Pt) (b : ℂ) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth q₀) :
    arakelovJRPotential C σ hSmooth q₀ b p = 0 := by
  by_cases hs : p ∈ (φ[q₀]).source
  · rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
      arakelovJRChartPotential,
      image_eq_zero_of_notMem_tsupport (arakelovJR_notMem_tsupport_of_notMem_compact C σ hSmooth
        q₀ hp hs), zero_mul, neg_zero]
  · exact complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hs

theorem arakelovJRResidual_eq_zero_off_compact (q₀ : Pt) (b : ℂ) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth q₀) :
    arakelovJRResidual C σ hSmooth A q₀ b p = 0 := by
  by_cases hs : p ∈ (φ[q₀]).source
  · rw [arakelovJRResidual, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
      arakelovJRChartResidual,
      image_eq_zero_of_notMem_tsupport (fun h => arakelovJR_notMem_tsupport_of_notMem_compact
        C σ hSmooth q₀ hp hs (chartLogResidual_tsupport_subset _ _ h)), mul_zero]
  · exact complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hs

/-- Off the compact support, both frozen objects vanish on a neighbourhood, for every pole. -/
theorem arakelovJR_eventually_notMem_compact (q₀ : Pt) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth q₀) :
    ∀ᶠ x in 𝓝 p, x ∉ arakelovJRCompact C σ hSmooth q₀ :=
  (arakelovJRCompact_isCompact C σ hSmooth q₀).isClosed.isOpen_compl.mem_nhds hp

/-- The value of the frozen parametrix near the pole region: `-log |φ₀ p - b|`. -/
theorem arakelovJRPotential_apply_near (q₀ : Pt) (b : ℂ) {p : Pt} (hs : p ∈ (φ[q₀]).source)
    (hp : (φ[q₀]) p ∈ closedBall a[q₀] (2 * ρ[q₀])) :
    arakelovJRPotential C σ hSmooth q₀ b p = -chartLogNormAt b ((φ[q₀]) p) := by
  rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
    arakelovJRChartPotential, arakelovJRCutoff_eq_one C σ hSmooth q₀ hp, one_mul]

/-! ### Joint continuity of the chart residual -/

theorem arakelovJRChartLogResidual_continuousAt (q₀ : Pt) {b₁ z₁ : ℂ}
    (hb : b₁ ∈ ball a[q₀] (ρ[q₀])) :
    ContinuousAt (fun x : ℂ × ℂ => chartLogResidual χ[q₀] x.1 x.2) (b₁, z₁) := by
  have hρ := arakelovJRRadius_pos C σ hSmooth q₀
  by_cases hz : z₁ ∈ ball a[q₀] (2 * ρ[q₀])
  · -- the cutoff is constant near `z₁`: the residual vanishes on a neighbourhood
    have hev : ∀ᶠ x : ℂ × ℂ in 𝓝 (b₁, z₁), chartLogResidual χ[q₀] x.1 x.2 = 0 := by
      have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (b₁, z₁), x.2 ∈ ball a[q₀] (2 * ρ[q₀]) :=
        continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
      filter_upwards [h1] with x hx
      exact chartLogResidual_eq_zero_of_eventuallyEq_const _ _ _ 1
        (arakelovJRCutoff_eventuallyEq_one C σ hSmooth q₀ (ball_subset_closedBall hx))
    exact (continuousAt_const (y := (0 : ℂ))).congr (hev.mono fun x hx => hx.symm)
  · have hne : z₁ - b₁ ≠ 0 := by
      refine sub_ne_zero.mpr ?_
      rintro rfl
      exact hz (ball_subset_ball (by linarith) hb)
    have hsub : ContinuousAt (fun x : ℂ × ℂ => x.2 - x.1) (b₁, z₁) :=
      (continuous_snd.sub continuous_fst).continuousAt
    have hlog : ContinuousAt (fun x : ℂ × ℂ => chartLogNormAt x.1 x.2) (b₁, z₁) :=
      ContinuousAt.comp (g := chartLogNorm) (chartLogNorm_contDiffAt hne).continuousAt hsub
    have hinv : ContinuousAt (fun x : ℂ × ℂ => (x.2 - x.1)⁻¹) (b₁, z₁) := hsub.inv₀ hne
    have hre : ContinuousAt (fun x : ℂ × ℂ => ((((x.2 - x.1)⁻¹).re : ℝ) : ℂ)) (b₁, z₁) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).continuousAt.comp hinv
    have him : ContinuousAt (fun x : ℂ × ℂ => ((((x.2 - x.1)⁻¹).im : ℝ) : ℂ)) (b₁, z₁) :=
      (Complex.continuous_ofReal.comp Complex.continuous_im).continuousAt.comp hinv
    have hT : ∀ f : 𝓓(Ω[q₀], ℂ), ContinuousAt (fun x : ℂ × ℂ => f x.2) (b₁, z₁) := fun f =>
      (f.contDiff.continuous.comp continuous_snd).continuousAt
    unfold chartLogResidual
    exact ((hT _).mul hlog).add (continuousAt_const.mul
      (((hT _).mul hre).sub ((hT _).mul him)))

/-- **Joint continuity of the frozen residual** in `(pole, point)`. -/
theorem arakelovJRResidual_continuousAt (q₀ : Pt) {q₁ p₁ : Pt} (hq₁ : q₁ ∈ (φ[q₀]).source)
    (hb : (φ[q₀]) q₁ ∈ ball a[q₀] (ρ[q₀])) :
    ContinuousAt (fun x : Pt × Pt => arakelovJRResidual C σ hSmooth A q₀ ((φ[q₀]) x.1) x.2)
      (q₁, p₁) := by
  have hφ : ContinuousAt (fun x : Pt × Pt => (φ[q₀]) x.1) (q₁, p₁) :=
    ((φ[q₀]).continuousAt hq₁).comp continuousAt_fst
  by_cases hp : p₁ ∈ (φ[q₀]).source
  · have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∈ (φ[q₀]).source :=
      continuousAt_snd.preimage_mem_nhds ((φ[q₀]).open_source.mem_nhds hp)
    have hψ : ContinuousAt (fun x : Pt × Pt => (φ[q₀]) x.2) (q₁, p₁) :=
      ((φ[q₀]).continuousAt hp).comp continuousAt_snd
    have hz : (φ[q₀]) p₁ ∈ (φ[q₀]).target := (φ[q₀]).map_source hp
    have hA : ContinuousAt (fun x : Pt × Pt =>
        (2 * (Real.pi : ℂ))⁻¹ * (A.weight ι[q₀] ((φ[q₀]) x.2) : ℂ)⁻¹) (q₁, p₁) := by
      have h1 : ContinuousAt (fun x : Pt × Pt => A.weight ι[q₀] ((φ[q₀]) x.2)) (q₁, p₁) :=
        ContinuousAt.comp (x := (q₁, p₁)) (f := fun x : Pt × Pt => (φ[q₀]) x.2) (g := A.weight ι[q₀])
          ((A.smooth ι[q₀]).continuousOn.continuousAt ((φ[q₀]).open_target.mem_nhds hz)) hψ
      have h2 : ContinuousAt (fun x : Pt × Pt => (A.weight ι[q₀] ((φ[q₀]) x.2) : ℂ)) (q₁, p₁) :=
        Complex.continuous_ofReal.continuousAt.comp h1
      exact continuousAt_const.mul (h2.inv₀ (Complex.ofReal_ne_zero.mpr (A.positive _ _ hz).ne'))
    have hR : ContinuousAt (fun x : Pt × Pt =>
        chartLogResidual χ[q₀] ((φ[q₀]) x.1) ((φ[q₀]) x.2)) (q₁, p₁) :=
      ContinuousAt.comp (x := (q₁, p₁)) (g := fun x : ℂ × ℂ => chartLogResidual χ[q₀] x.1 x.2)
        (f := fun x : Pt × Pt => ((φ[q₀]) x.1, (φ[q₀]) x.2))
        (arakelovJRChartLogResidual_continuousAt C σ hSmooth q₀ (z₁ := (φ[q₀]) p₁) hb)
        (hφ.prodMk hψ)
    refine (hA.mul hR).congr ?_
    filter_upwards [hev] with x hx
    simp only [Pi.mul_apply]
    rw [arakelovJRResidual, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hx,
      arakelovJRChartResidual]
  · have hK : p₁ ∉ arakelovJRCompact C σ hSmooth q₀ := fun h => hp (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[q₀]).map_target ((χ[q₀]).tsupport_subset hz))
    have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∉ arakelovJRCompact C σ hSmooth q₀ :=
      continuousAt_snd.preimage_mem_nhds (arakelovJR_eventually_notMem_compact C σ hSmooth q₀ hK)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hev] with x hx
    exact (arakelovJRResidual_eq_zero_off_compact C σ hSmooth A q₀ _ hx).symm

/-- **Joint continuity of the frozen parametrix off the diagonal.** -/
theorem arakelovJRPotential_continuousAt (q₀ : Pt) {q₁ p₁ : Pt} (hq₁ : q₁ ∈ (φ[q₀]).source)
    (hpq : p₁ ≠ q₁) :
    ContinuousAt (fun x : Pt × Pt => arakelovJRPotential C σ hSmooth q₀ ((φ[q₀]) x.1) x.2)
      (q₁, p₁) := by
  have hφ : ContinuousAt (fun x : Pt × Pt => (φ[q₀]) x.1) (q₁, p₁) :=
    ((φ[q₀]).continuousAt hq₁).comp continuousAt_fst
  by_cases hp : p₁ ∈ (φ[q₀]).source
  · have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∈ (φ[q₀]).source :=
      continuousAt_snd.preimage_mem_nhds ((φ[q₀]).open_source.mem_nhds hp)
    have hψ : ContinuousAt (fun x : Pt × Pt => (φ[q₀]) x.2) (q₁, p₁) :=
      ((φ[q₀]).continuousAt hp).comp continuousAt_snd
    have hne : (φ[q₀]) p₁ - (φ[q₀]) q₁ ≠ 0 :=
      sub_ne_zero.mpr fun h => hpq ((φ[q₀]).injOn hp hq₁ h)
    have hlog : ContinuousAt (fun x : Pt × Pt =>
        chartLogNormAt ((φ[q₀]) x.1) ((φ[q₀]) x.2)) (q₁, p₁) :=
      ContinuousAt.comp (g := chartLogNorm) (chartLogNorm_contDiffAt hne).continuousAt
        (hψ.sub hφ)
    have hχ : ContinuousAt (fun x : Pt × Pt => χ[q₀] ((φ[q₀]) x.2)) (q₁, p₁) :=
      (χ[q₀]).contDiff.continuous.continuousAt.comp hψ
    refine (hχ.mul hlog).neg.congr ?_
    filter_upwards [hev] with x hx
    simp only [Pi.mul_apply]
    rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hx,
      arakelovJRChartPotential]
  · have hK : p₁ ∉ arakelovJRCompact C σ hSmooth q₀ := fun h => hp (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[q₀]).map_target ((χ[q₀]).tsupport_subset hz))
    have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∉ arakelovJRCompact C σ hSmooth q₀ :=
      continuousAt_snd.preimage_mem_nhds (arakelovJR_eventually_notMem_compact C σ hSmooth q₀ hK)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hev] with x hx
    exact (arakelovJRPotential_eq_zero_off_compact C σ hSmooth q₀ _ hx).symm

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
