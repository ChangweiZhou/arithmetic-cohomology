import FaltingsArakelovVolumeC0Bound

/-! # MJR (2), part 1: the frozen-chart parametrix

Route (b) of rr/FaltingsArakelovVolumeJointRegularity.lean, localized. Fix a point `B`, its
canonical chart `φ₀` with `a₀ = φ₀ B`, a radius `ρ` with `closedBall a₀ (4ρ)` in the chart
target, and ONE cutoff `χ₀` (independent of the pole) equal to `1` near `closedBall a₀ (2ρ)`.
For `b ∈ ball a₀ ρ` (the coordinate of a pole `q` near `B`):
* `arakelovJRPotential B b = ext(-χ₀ log|z - b|)`: the frozen parametrix;
* `arakelovJRResidual A B b = ext((2π A)⁻¹ R(χ₀, b))`: its Faltings Laplacian off the pole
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

/-- **A frozen base**: a canonical chart (centre `c`) and a point `p` of its source; the frozen
ball is centred at `φ_c p`. -/
structure ArakelovJRBase where
  c : Pt
  p : Pt
  mem : p ∈ (φ[c]).source

/-- The base at a point, in its own canonical chart. -/
def ArakelovJRBase.self (q : Pt) : ArakelovJRBase C σ hSmooth :=
  ⟨q, q, arakelovJR_mem_source C σ hSmooth q⟩

theorem arakelovJR_exists_radius (B : ArakelovJRBase C σ hSmooth) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall ((φ[B.c]) B.p) (4 * ρ) ⊆ (φ[B.c]).target := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (φ[B.c]).open_target _
    ((φ[B.c]).map_source B.mem)
  exact ⟨ε / 8, by positivity, (closedBall_subset_ball (by linarith)).trans hb⟩

/-- The frozen radius at `B`. -/
def arakelovJRRadius (B : ArakelovJRBase C σ hSmooth) : ℝ := Classical.choose (arakelovJR_exists_radius C σ hSmooth B)

local notation "ρ[" q "]" => arakelovJRRadius C σ hSmooth q
local notation "a[" q "]" => (complexFibreLineFrameChart C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ (ArakelovJRBase.c q))) (ArakelovJRBase.p q)

theorem arakelovJRRadius_pos (B : ArakelovJRBase C σ hSmooth) : 0 < ρ[B] :=
  (Classical.choose_spec (arakelovJR_exists_radius C σ hSmooth B)).1

theorem arakelovJRRadius_subset (B : ArakelovJRBase C σ hSmooth) : closedBall a[B] (4 * ρ[B]) ⊆ (φ[B.c]).target :=
  (Classical.choose_spec (arakelovJR_exists_radius C σ hSmooth B)).2

theorem arakelovJR_closedBall_two_subset (B : ArakelovJRBase C σ hSmooth) :
    closedBall a[B] (2 * ρ[B]) ⊆ (Ω[B.c] : Set ℂ) :=
  (closedBall_subset_closedBall (by linarith [arakelovJRRadius_pos C σ hSmooth B])).trans
    (arakelovJRRadius_subset C σ hSmooth B)

/-- **The frozen cutoff**: one near `closedBall a₀ (2ρ)`, supported in the chart. -/
def arakelovJRCutoff (B : ArakelovJRBase C σ hSmooth) : 𝓓(Ω[B.c], ℂ) :=
  TestFunction.postcompCLM Complex.ofRealCLM
    (chartCompactTargetCutoff Ω[B.c] (closedBall a[B] (2 * ρ[B])) (isCompact_closedBall _ _)
      (arakelovJR_closedBall_two_subset C σ hSmooth B))

local notation "χ[" q "]" => arakelovJRCutoff C σ hSmooth q

theorem arakelovJRCutoff_eventuallyEq_one (B : ArakelovJRBase C σ hSmooth) {z : ℂ}
    (hz : z ∈ closedBall a[B] (2 * ρ[B])) :
    (χ[B] : ℂ → ℂ) =ᶠ[𝓝 z] fun _ => 1 := by
  have h := (chartCompactTargetCutoff_eq_one_nhds Ω[B.c] (closedBall a[B] (2 * ρ[B]))
    (isCompact_closedBall _ _) (arakelovJR_closedBall_two_subset C σ hSmooth B)).filter_mono
    (nhds_le_nhdsSet hz)
  filter_upwards [h] with w hw
  change (chartCompactTargetCutoff Ω[B.c] (closedBall a[B] (2 * ρ[B]))
    (isCompact_closedBall _ _) (arakelovJR_closedBall_two_subset C σ hSmooth B) w : ℂ) = 1
  rw [hw, Complex.ofReal_one]

theorem arakelovJRCutoff_eq_one (B : ArakelovJRBase C σ hSmooth) {z : ℂ} (hz : z ∈ closedBall a[B] (2 * ρ[B])) :
    χ[B] z = 1 :=
  (arakelovJRCutoff_eventuallyEq_one C σ hSmooth B hz).self_of_nhds

/-- The chart parametrix `-χ₀(z) log|z - b|`. -/
def arakelovJRChartPotential (B : ArakelovJRBase C σ hSmooth) (b z : ℂ) : ℂ := -(χ[B] z * chartLogNormAt b z)

/-- **The frozen parametrix** with pole coordinate `b`. -/
def arakelovJRPotential (B : ArakelovJRBase C σ hSmooth) (b : ℂ) : Pt → ℂ :=
  complexFibreBorelChartExtension C σ hSmooth O ι[B.c] (arakelovJRChartPotential C σ hSmooth B b)

variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The chart residual `(2π A)⁻¹ R(χ₀, b)`. -/
def arakelovJRChartResidual (B : ArakelovJRBase C σ hSmooth) (b z : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * (A.weight ι[B.c] z : ℂ)⁻¹ * chartLogResidual χ[B] b z

/-- **The frozen residual**: the Faltings Laplacian of the frozen parametrix off its pole. -/
def arakelovJRResidual (B : ArakelovJRBase C σ hSmooth) (b : ℂ) : Pt → ℂ :=
  complexFibreBorelChartExtension C σ hSmooth O ι[B.c] (arakelovJRChartResidual C σ hSmooth A B b)

/-- The compact chart support of the cutoff, on the surface. -/
def arakelovJRCompact (B : ArakelovJRBase C σ hSmooth) : Set Pt := (φ[B.c]).symm '' tsupport (χ[B] : ℂ → ℂ)

theorem arakelovJRCompact_isCompact (B : ArakelovJRBase C σ hSmooth) : IsCompact (arakelovJRCompact C σ hSmooth B) :=
  (χ[B]).hasCompactSupport.image_of_continuousOn
    ((φ[B.c]).continuousOn_symm.mono (χ[B]).tsupport_subset)

theorem arakelovJR_notMem_tsupport_of_notMem_compact (B : ArakelovJRBase C σ hSmooth) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth B) (hs : p ∈ (φ[B.c]).source) :
    (φ[B.c]) p ∉ tsupport (χ[B] : ℂ → ℂ) := fun h =>
  hp ⟨_, h, (φ[B.c]).left_inv hs⟩

theorem arakelovJRPotential_eq_zero_off_compact (B : ArakelovJRBase C σ hSmooth) (b : ℂ) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth B) :
    arakelovJRPotential C σ hSmooth B b p = 0 := by
  by_cases hs : p ∈ (φ[B.c]).source
  · rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
      arakelovJRChartPotential,
      image_eq_zero_of_notMem_tsupport (arakelovJR_notMem_tsupport_of_notMem_compact C σ hSmooth
        B hp hs), zero_mul, neg_zero]
  · exact complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hs

theorem arakelovJRResidual_eq_zero_off_compact (B : ArakelovJRBase C σ hSmooth) (b : ℂ) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth B) :
    arakelovJRResidual C σ hSmooth A B b p = 0 := by
  by_cases hs : p ∈ (φ[B.c]).source
  · rw [arakelovJRResidual, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
      arakelovJRChartResidual,
      image_eq_zero_of_notMem_tsupport (fun h => arakelovJR_notMem_tsupport_of_notMem_compact
        C σ hSmooth B hp hs (chartLogResidual_tsupport_subset _ _ h)), mul_zero]
  · exact complexFibreBorelChartExtension_eq_zero C σ hSmooth O _ _ hs

/-- Off the compact support, both frozen objects vanish on a neighbourhood, for every pole. -/
theorem arakelovJR_eventually_notMem_compact (B : ArakelovJRBase C σ hSmooth) {p : Pt}
    (hp : p ∉ arakelovJRCompact C σ hSmooth B) :
    ∀ᶠ x in 𝓝 p, x ∉ arakelovJRCompact C σ hSmooth B :=
  (arakelovJRCompact_isCompact C σ hSmooth B).isClosed.isOpen_compl.mem_nhds hp

/-- The value of the frozen parametrix near the pole region: `-log |φ₀ p - b|`. -/
theorem arakelovJRPotential_apply_near (B : ArakelovJRBase C σ hSmooth) (b : ℂ) {p : Pt} (hs : p ∈ (φ[B.c]).source)
    (hp : (φ[B.c]) p ∈ closedBall a[B] (2 * ρ[B])) :
    arakelovJRPotential C σ hSmooth B b p = -chartLogNormAt b ((φ[B.c]) p) := by
  rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hs,
    arakelovJRChartPotential, arakelovJRCutoff_eq_one C σ hSmooth B hp, one_mul]

/-! ### Joint continuity of the chart residual -/

theorem arakelovJRChartLogResidual_continuousAt (B : ArakelovJRBase C σ hSmooth) {b₁ z₁ : ℂ}
    (hb : b₁ ∈ ball a[B] (ρ[B])) :
    ContinuousAt (fun x : ℂ × ℂ => chartLogResidual χ[B] x.1 x.2) (b₁, z₁) := by
  have hρ := arakelovJRRadius_pos C σ hSmooth B
  by_cases hz : z₁ ∈ ball a[B] (2 * ρ[B])
  · -- the cutoff is constant near `z₁`: the residual vanishes on a neighbourhood
    have hev : ∀ᶠ x : ℂ × ℂ in 𝓝 (b₁, z₁), chartLogResidual χ[B] x.1 x.2 = 0 := by
      have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (b₁, z₁), x.2 ∈ ball a[B] (2 * ρ[B]) :=
        continuousAt_snd.preimage_mem_nhds (isOpen_ball.mem_nhds hz)
      filter_upwards [h1] with x hx
      exact chartLogResidual_eq_zero_of_eventuallyEq_const _ _ _ 1
        (arakelovJRCutoff_eventuallyEq_one C σ hSmooth B (ball_subset_closedBall hx))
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
    have hT : ∀ f : 𝓓(Ω[B.c], ℂ), ContinuousAt (fun x : ℂ × ℂ => f x.2) (b₁, z₁) := fun f =>
      (f.contDiff.continuous.comp continuous_snd).continuousAt
    unfold chartLogResidual
    exact ((hT _).mul hlog).add (continuousAt_const.mul
      (((hT _).mul hre).sub ((hT _).mul him)))

/-- **Joint continuity of the frozen residual** in `(pole, point)`. -/
theorem arakelovJRResidual_continuousAt (B : ArakelovJRBase C σ hSmooth) {q₁ p₁ : Pt} (hq₁ : q₁ ∈ (φ[B.c]).source)
    (hb : (φ[B.c]) q₁ ∈ ball a[B] (ρ[B])) :
    ContinuousAt (fun x : Pt × Pt => arakelovJRResidual C σ hSmooth A B ((φ[B.c]) x.1) x.2)
      (q₁, p₁) := by
  have hφ : ContinuousAt (fun x : Pt × Pt => (φ[B.c]) x.1) (q₁, p₁) :=
    ((φ[B.c]).continuousAt hq₁).comp continuousAt_fst
  by_cases hp : p₁ ∈ (φ[B.c]).source
  · have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∈ (φ[B.c]).source :=
      continuousAt_snd.preimage_mem_nhds ((φ[B.c]).open_source.mem_nhds hp)
    have hψ : ContinuousAt (fun x : Pt × Pt => (φ[B.c]) x.2) (q₁, p₁) :=
      ((φ[B.c]).continuousAt hp).comp continuousAt_snd
    have hz : (φ[B.c]) p₁ ∈ (φ[B.c]).target := (φ[B.c]).map_source hp
    have hA : ContinuousAt (fun x : Pt × Pt =>
        (2 * (Real.pi : ℂ))⁻¹ * (A.weight ι[B.c] ((φ[B.c]) x.2) : ℂ)⁻¹) (q₁, p₁) := by
      have h1 : ContinuousAt (fun x : Pt × Pt => A.weight ι[B.c] ((φ[B.c]) x.2)) (q₁, p₁) :=
        ContinuousAt.comp (x := (q₁, p₁)) (f := fun x : Pt × Pt => (φ[B.c]) x.2) (g := A.weight ι[B.c])
          ((A.smooth ι[B.c]).continuousOn.continuousAt ((φ[B.c]).open_target.mem_nhds hz)) hψ
      have h2 : ContinuousAt (fun x : Pt × Pt => (A.weight ι[B.c] ((φ[B.c]) x.2) : ℂ)) (q₁, p₁) :=
        Complex.continuous_ofReal.continuousAt.comp h1
      exact continuousAt_const.mul (h2.inv₀ (Complex.ofReal_ne_zero.mpr (A.positive _ _ hz).ne'))
    have hR : ContinuousAt (fun x : Pt × Pt =>
        chartLogResidual χ[B] ((φ[B.c]) x.1) ((φ[B.c]) x.2)) (q₁, p₁) :=
      ContinuousAt.comp (x := (q₁, p₁)) (g := fun x : ℂ × ℂ => chartLogResidual χ[B] x.1 x.2)
        (f := fun x : Pt × Pt => ((φ[B.c]) x.1, (φ[B.c]) x.2))
        (arakelovJRChartLogResidual_continuousAt C σ hSmooth B (z₁ := (φ[B.c]) p₁) hb)
        (hφ.prodMk hψ)
    refine (hA.mul hR).congr ?_
    filter_upwards [hev] with x hx
    simp only [Pi.mul_apply]
    rw [arakelovJRResidual, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hx,
      arakelovJRChartResidual]
  · have hK : p₁ ∉ arakelovJRCompact C σ hSmooth B := fun h => hp (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[B.c]).map_target ((χ[B]).tsupport_subset hz))
    have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∉ arakelovJRCompact C σ hSmooth B :=
      continuousAt_snd.preimage_mem_nhds (arakelovJR_eventually_notMem_compact C σ hSmooth B hK)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hev] with x hx
    exact (arakelovJRResidual_eq_zero_off_compact C σ hSmooth A B _ hx).symm

/-- **Joint continuity of the frozen parametrix off the diagonal.** -/
theorem arakelovJRPotential_continuousAt (B : ArakelovJRBase C σ hSmooth) {q₁ p₁ : Pt} (hq₁ : q₁ ∈ (φ[B.c]).source)
    (hpq : p₁ ≠ q₁) :
    ContinuousAt (fun x : Pt × Pt => arakelovJRPotential C σ hSmooth B ((φ[B.c]) x.1) x.2)
      (q₁, p₁) := by
  have hφ : ContinuousAt (fun x : Pt × Pt => (φ[B.c]) x.1) (q₁, p₁) :=
    ((φ[B.c]).continuousAt hq₁).comp continuousAt_fst
  by_cases hp : p₁ ∈ (φ[B.c]).source
  · have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∈ (φ[B.c]).source :=
      continuousAt_snd.preimage_mem_nhds ((φ[B.c]).open_source.mem_nhds hp)
    have hψ : ContinuousAt (fun x : Pt × Pt => (φ[B.c]) x.2) (q₁, p₁) :=
      ((φ[B.c]).continuousAt hp).comp continuousAt_snd
    have hne : (φ[B.c]) p₁ - (φ[B.c]) q₁ ≠ 0 :=
      sub_ne_zero.mpr fun h => hpq ((φ[B.c]).injOn hp hq₁ h)
    have hlog : ContinuousAt (fun x : Pt × Pt =>
        chartLogNormAt ((φ[B.c]) x.1) ((φ[B.c]) x.2)) (q₁, p₁) :=
      ContinuousAt.comp (g := chartLogNorm) (chartLogNorm_contDiffAt hne).continuousAt
        (hψ.sub hφ)
    have hχ : ContinuousAt (fun x : Pt × Pt => χ[B] ((φ[B.c]) x.2)) (q₁, p₁) :=
      (χ[B]).contDiff.continuous.continuousAt.comp hψ
    refine (hχ.mul hlog).neg.congr ?_
    filter_upwards [hev] with x hx
    simp only [Pi.mul_apply]
    rw [arakelovJRPotential, complexFibreBorelChartExtension_apply C σ hSmooth O _ _ hx,
      arakelovJRChartPotential]
  · have hK : p₁ ∉ arakelovJRCompact C σ hSmooth B := fun h => hp (by
      obtain ⟨z, hz, rfl⟩ := h
      exact (φ[B.c]).map_target ((χ[B]).tsupport_subset hz))
    have hev : ∀ᶠ x : Pt × Pt in 𝓝 (q₁, p₁), x.2 ∉ arakelovJRCompact C σ hSmooth B :=
      continuousAt_snd.preimage_mem_nhds (arakelovJR_eventually_notMem_compact C σ hSmooth B hK)
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [hev] with x hx
    exact (arakelovJRPotential_eq_zero_off_compact C σ hSmooth B _ hx).symm

end Surface
end ArithCoh.Faltings.RiemannRochConstruction
