module

public import RequestProject.Jorgenson.UniformHeat.PlaneLeaves
public import RequestProject.Archimedean.ChartHeatDiagonalJetUniformBounds
public import RequestProject.Archimedean.ChartHeatNormalizedAmplitudeTaylor
public import RequestProject.Archimedean.ChartHeatNormalizedTaylorRemainder
public import RequestProject.Archimedean.ChartHeatSecondAmplitudeVariation
public import RequestProject.Archimedean.ChartHeatSecondExponentialVariation
public import RequestProject.Archimedean.ChartHeatSecondFrozenJetBounds
public import RequestProject.Archimedean.ChartHeatTwoPointMetricJet
public import RequestProject.Archimedean.ChartHeatExponentialMetricTaylor

/-!
Uniform (in the plane family parameter) metric Taylor, jet and Gaussian bounds.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Metric MeasureTheory
open scoped ContDiff

namespace ArithCoh.Archimedean

open ArithCoh.Archimedean.UniformHeat

set_option synthInstance.maxHeartbeats 400000

theorem exists_uniform_exponentialMetricTaylorBound {Ω : Opens ℂ} (Fm : UniformHeat.PlaneFamily Ω)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0,∀ κ ∈ Icc (0 : ℝ) 1, ∀ x ∈ closedBall z₀ R, ∀ y ∈ closedBall z₀ R,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ,
      |chartHeatNormalizedDiagonalExponential ((Fm.A κ) x) ((Fm.A κ) y) v r -
          chartHeatNormalizedDiagonalExponential ((Fm.A κ) x) ((Fm.A κ) x) v r| ≤
        C * ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ∧
      |chartHeatNormalizedDiagonalExponential ((Fm.A κ) x) ((Fm.A κ) y) v r -
          chartHeatNormalizedDiagonalExponential ((Fm.A κ) x) ((Fm.A κ) x) v r -
          (-v * fderiv ℝ (Fm.A κ) x (y - x) * ‖r‖ ^ 2) *
            chartHeatNormalizedDiagonalExponential ((Fm.A κ) x) ((Fm.A κ) x) v r| ≤
        C * (‖r‖ ^ 2 + ‖r‖ ^ 4) * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by
  obtain ⟨α, hα, Amax, hαmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M₀, hM₀1, hM₀⟩ := Fm.exists_uniform_jet_bounds (isCompact_closedBall z₀ R) hKΩ
  let M := M₀
  have hM : 0 ≤ M := by dsimp [M]; linarith
  have hMb : ∀ w ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ (Fm.A w) z‖ ≤ M :=
    fun w hw z hz => (hM₀ w hw z hz).2.1
  obtain ⟨T, hT, hTaylor⟩ := Fm.jointSmooth.exists_firstOrderTaylorBound hKΩ
  let C := M + M ^ 2 + T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMC : M ≤ C := by dsimp [C]; nlinarith
  have hTC : M ^ 2 + T ≤ C := by dsimp [C]; linarith
  refine ⟨α, hα, C, hC, fun κ hκ => ?_⟩
  have hA := Fm.smooth κ
  have hApos := Fm.pos κ hκ
  have hAb := hAb κ hκ
  have hMb := hMb κ hκ
  have hTaylor := hTaylor κ hκ
  generalize Fm.A κ = A at hA hApos hAb hMb hTaylor ⊢
  have hLip (x : ℂ) (hx : x ∈ closedBall z₀ R)
      (y : ℂ) (hy : y ∈ closedBall z₀ R) : |A y - A x| ≤ M * ‖y - x‖ := by
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp))
      hMb (convex_closedBall z₀ R) hx hy
  intro x hx y hy v hv r
  have hax : α ≤ A x := (hAb x hx).1
  have hay : α ≤ A y := (hAb y hy).1
  have hL := hLip x hx y hy
  have hL2 : |A y - A x| ^ 2 ≤ M ^ 2 * ‖y - x‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL 2
  have hTA : |A y - A x - fderiv ℝ A x (y - x)| ≤ T * ‖y - x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs] using hTaylor x hx y hy
  have hE0 : 0 < chartHeatNormalizedDiagonalExponential (A x) (A x) v r :=
    Real.exp_pos _
  have hEbound := chartHeatNormalizedDiagonalExponential_le hax hax hv r
  let P := -v * ‖r‖ ^ 2 * chartHeatNormalizedDiagonalExponential (A x) (A x) v r
  have hP : |P| ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) := by
    simp only [P, abs_mul, abs_neg, abs_of_nonneg hv.1, abs_pow,
      abs_of_nonneg (norm_nonneg r), abs_of_pos hE0]
    exact mul_le_mul
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hv.2 (sq_nonneg ‖r‖))
      hEbound hE0.le (sq_nonneg _)
  constructor
  · calc
      _ ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * |A y - A x| :=
        chartHeatNormalizedDiagonalExponential_sub_le hax hay hv r
      _ ≤ ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * (M * ‖y - x‖) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      _ = M * ‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ := by ring
      _ ≤ _ := by gcongr
  · have hid :
        chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r -
          (-v * fderiv ℝ A x (y - x) * ‖r‖ ^ 2) *
            chartHeatNormalizedDiagonalExponential (A x) (A x) v r =
        (chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
          chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)) +
          P * (A y - A x - fderiv ℝ A x (y - x)) := by dsimp [P]; ring
    have hscalar := chartHeatNormalizedDiagonalExponential_scalarTaylor_le hax hay hv r
    change |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
      chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| ≤ _ at hscalar
    have hpoly : M ^ 2 * ‖r‖ ^ 4 + T * ‖r‖ ^ 2 ≤
        (M ^ 2 + T) * (‖r‖ ^ 2 + ‖r‖ ^ 4) := by
      nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖r‖),
        mul_nonneg hT (pow_nonneg (norm_nonneg r) 4)]
    rw [hid]
    calc
      _ ≤ |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
            chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| +
          |P| * |A y - A x - fderiv ℝ A x (y - x)| := by
        calc
          _ ≤ |chartHeatNormalizedDiagonalExponential (A x) (A y) v r -
                chartHeatNormalizedDiagonalExponential (A x) (A x) v r - P * (A y - A x)| +
              |P * (A y - A x - fderiv ℝ A x (y - x))| := abs_add_le _ _
          _ = _ := by rw [abs_mul]
      _ ≤ (‖r‖ ^ 4 * Real.exp (-α * ‖r‖ ^ 2)) * (M ^ 2 * ‖y - x‖ ^ 2) +
          (‖r‖ ^ 2 * Real.exp (-α * ‖r‖ ^ 2)) * (T * ‖y - x‖ ^ 2) :=
        add_le_add (hscalar.trans (mul_le_mul_of_nonneg_left hL2 (by positivity)))
          (mul_le_mul hP hTA (abs_nonneg _) (by positivity))
      _ = (M ^ 2 * ‖r‖ ^ 4 + T * ‖r‖ ^ 2) *
          Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by ring
      _ ≤ ((M ^ 2 + T) * (‖r‖ ^ 2 + ‖r‖ ^ 4)) *
          Real.exp (-α * ‖r‖ ^ 2) * ‖y - x‖ ^ 2 := by gcongr
      _ ≤ _ := by gcongr


theorem exists_uniform_twoPointMetricJetBound {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω)
    (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      |((Fm.A υ) (x + ε • p) - (Fm.A υ) (x + ε • q)) / ε - fderiv ℝ (Fm.A υ) x (p - q)| ≤
        C * ε * (‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖) := by
  obtain ⟨CA, hCA, hTaylor⟩ := Fm.jointSmooth.exists_firstOrderTaylorBound hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨CA + M, add_nonneg hCA hM0, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hTaylor := hTaylor υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      DifferentiableAt ℝ (fderiv ℝ A) z :=
    ((hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).fderiv_right
      (m := ∞) (by simp)).differentiableAt (by simp)
  have hDLip (x : ℂ) (hx : x ∈ closedBall z₀ R)
      (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      ‖fderiv ℝ A z - fderiv ℝ A x‖ ≤ M * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun w hw => (hMb w hw).2.2.1) (convex_closedBall z₀ R) hx hz
  intro x hx ε hε p q hp hq
  let y := x + ε • p
  let z := x + ε • q
  have hyz : y - z = ε • (p - q) := by
    dsimp only [y, z]
    rw [smul_sub]
    abel
  have hzx : z - x = ε • q := by
    dsimp only [z]
    abel
  have hnyz : ‖y - z‖ = ε * ‖p - q‖ := by
    rw [hyz, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hnzx : ‖z - x‖ = ε * ‖q‖ := by
    rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hlinear : fderiv ℝ A x (y - z) = ε * fderiv ℝ A x (p - q) := by
    rw [hyz]
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul ε (p - q)
  have hTA : |A y - A z - fderiv ℝ A z (y - z)| ≤ CA * (ε * ‖p - q‖) ^ 2 := by
    simpa only [Real.norm_eq_abs, hnyz] using hTaylor z hq y hp
  have hDdiff : |fderiv ℝ A z (y - z) - fderiv ℝ A x (y - z)| ≤
      (M * (ε * ‖q‖)) * (ε * ‖p - q‖) := by
    have h := ((fderiv ℝ A z - fderiv ℝ A x).le_opNorm (y - z)).trans
      (mul_le_mul_of_nonneg_right (hDLip x hx z hq) (norm_nonneg _))
    simpa only [ContinuousLinearMap.sub_apply, Real.norm_eq_abs, hnyz, hnzx] using h
  have hid : A y - A z - fderiv ℝ A x (y - z) =
      (A y - A z - fderiv ℝ A z (y - z)) +
        (fderiv ℝ A z (y - z) - fderiv ℝ A x (y - z)) := by ring
  have hrem : |A y - A z - fderiv ℝ A x (y - z)| ≤
      CA * (ε * ‖p - q‖) ^ 2 + (M * (ε * ‖q‖)) * (ε * ‖p - q‖) := by
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hTA hDdiff)
  have hquot : (A y - A z) / ε - fderiv ℝ A x (p - q) =
      (A y - A z - fderiv ℝ A x (y - z)) / ε := by
    rw [hlinear]
    field_simp [hε.ne']
  change |(A y - A z) / ε - fderiv ℝ A x (p - q)| ≤ _
  rw [hquot, abs_div, abs_of_pos hε]
  calc
    _ ≤ (CA * (ε * ‖p - q‖) ^ 2 +
        (M * (ε * ‖q‖)) * (ε * ‖p - q‖)) / ε :=
      div_le_div_of_nonneg_right hrem hε.le
    _ = ε * (CA * ‖p - q‖ ^ 2 + M * (‖q‖ * ‖p - q‖)) := by
      field_simp [hε.ne']
      <;> ring
    _ ≤ ε * ((CA + M) * ‖p - q‖ ^ 2 + (CA + M) * (‖q‖ * ‖p - q‖)) := by
      gcongr <;> linarith
    _ = _ := by ring


theorem exists_uniform_normalizedAmplitudeTaylorBound {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω)
    (hH : ContDiffOn ℝ ∞ H Ω)
    (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ, ∀ δ : ℝ,
      x + δ • r ∈ closedBall z₀ R →
      ‖chartHeatNormalizedAmplitude (Fm.A υ) H x v r δ -
        (δ : ℂ) * chartHeatNormalizedAmplitudeLinearJet (Fm.A υ) H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedAmplitudeQuadraticJet (Fm.A υ) H x v r‖ ≤
          C * |δ| ^ 3 * (1 + ‖r‖) ^ 5 := by
  have hD : ContDiffOn ℝ ∞ (chartHeatLogMetricDerivative H) Ω := by
    intro x hx
    exact (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds hx)) (hHpos x hx).ne').contDiffWithinAt
  obtain ⟨CA, hCA, hTA⟩ := Fm.jointSmooth.exists_secondOrderTaylorBound hKΩ
  obtain ⟨CD, hCD, hTD⟩ := exists_chartHeatFirstOrderTaylorBound hD hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M * (CA + CD), by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hTA := hTA υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx v hv r δ hy
  let y := x + δ • r
  let p := 1 + ‖r‖
  let P := -1 + A x * (1 - v) * ‖r‖ ^ 2
  let RA := A y - A x - fderiv ℝ A x (δ • r) -
    (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ A) x (δ • r) (δ • r)
  let RD := chartHeatLogMetricDerivative H y - chartHeatLogMetricDerivative H x -
    fderiv ℝ (chartHeatLogMetricDerivative H) x (δ • r)
  have hRA : |RA| ≤ CA * (|δ| * ‖r‖) ^ 3 := by
    simpa only [RA, y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, smul_eq_mul] using
      hTA x hx (x + δ • r) hy
  have hRD : ‖RD‖ ≤ CD * (|δ| * ‖r‖) ^ 2 := by
    simpa only [RD, y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] using
      hTD x hx (x + δ • r) hy
  have hAx : |A x| ≤ M := (hMb x hx).1
  have hP : |P| ≤ M * p ^ 2 := chartHeatNormalizedPrincipalFactor_le hM hAx hv r
  have hp : 1 ≤ p := by dsimp [p]; linarith [norm_nonneg r]
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hr3p5 : ‖r‖ ^ 3 ≤ p ^ 5 :=
    (pow_le_pow_left₀ (norm_nonneg r) hrp 3).trans (pow_le_pow_right₀ hp (by decide))
  have hr3p2 : ‖r‖ ^ 3 * p ^ 2 ≤ p ^ 5 := by
    calc
      _ ≤ p ^ 3 * p ^ 2 := by gcongr
      _ = _ := by ring
  have hDAδ : fderiv ℝ A x (δ • r) = δ * fderiv ℝ A x r := by
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul δ r
  have hDDAδ : fderiv ℝ (fderiv ℝ A) x (δ • r) (δ • r) =
      δ ^ 2 * fderiv ℝ (fderiv ℝ A) x r r := by
    rw [(fderiv ℝ (fderiv ℝ A) x).map_smul δ r,
      ContinuousLinearMap.smul_apply, (fderiv ℝ (fderiv ℝ A) x r).map_smul δ r]
    simp only [smul_eq_mul]
    ring
  have hDδ : fderiv ℝ (chartHeatLogMetricDerivative H) x (δ • r) =
      (δ : ℂ) * fderiv ℝ (chartHeatLogMetricDerivative H) x r := by
    simpa only [Complex.real_smul] using
      (fderiv ℝ (chartHeatLogMetricDerivative H) x).map_smul δ r
  have hid : chartHeatNormalizedAmplitude A H x v r δ -
        (δ : ℂ) * chartHeatNormalizedAmplitudeLinearJet A H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedAmplitudeQuadraticJet A H x v r =
      (RA : ℂ) * (P : ℂ) + (δ : ℂ) * (A x : ℂ) * RD * r := by
    unfold chartHeatNormalizedAmplitude chartHeatNormalizedAmplitudeLinearJet
      chartHeatNormalizedAmplitudeQuadraticJet
    dsimp only [RA, RD, P, y]
    rw [hDAδ, hDDAδ, hDδ]
    push_cast
    ring
  rw [hid]
  calc
    _ ≤ |RA| * |P| + |δ| * |A x| * ‖RD‖ * ‖r‖ := by
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le
        ((RA : ℂ) * (P : ℂ)) ((δ : ℂ) * (A x : ℂ) * RD * r)
    _ ≤ (CA * (|δ| * ‖r‖) ^ 3) * (M * p ^ 2) +
        |δ| * M * (CD * (|δ| * ‖r‖) ^ 2) * ‖r‖ := by gcongr
    _ = M * (CA * (‖r‖ ^ 3 * p ^ 2) + CD * ‖r‖ ^ 3) * |δ| ^ 3 := by ring
    _ ≤ M * (CA * p ^ 5 + CD * p ^ 5) * |δ| ^ 3 := by gcongr
    _ = _ := by ring


theorem exists_uniform_normalizedNumeratorTaylorBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ r : ℂ, ∀ δ : ℝ,
      x + δ • r ∈ closedBall z₀ R →
      ‖chartHeatNormalizedDiagonalNumerator (Fm.A υ) H x v r δ -
        (δ : ℂ) * chartHeatNormalizedDiagonalLinearJet (Fm.A υ) H x v r -
        (δ : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet (Fm.A υ) H x v r‖ ≤
          C * |δ| ^ 3 * (1 + ‖r‖) ^ 10 * Real.exp (-α * ‖r‖ ^ 2) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨β, hβ, CE, hCE, hExp⟩ :=
    exists_uniform_exponentialMetricTaylorBound Fm hKΩ
  obtain ⟨CA, hCA, hAmp⟩ := exists_uniform_normalizedAmplitudeTaylorBound Fm hH hHpos hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  let α := min a β
  have hα : 0 < α := lt_min ha hβ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨α, hα, CA + 6 * M ^ 2 * CE, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hAb := hAb υ hυ
  have hExp := hExp υ hυ
  have hAmp := hAmp υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx v hv r δ hy
  let y := x + δ • r
  let p := 1 + ‖r‖
  let G := Real.exp (-α * ‖r‖ ^ 2)
  let U := chartHeatNormalizedAmplitude A H x v r δ
  let U₁ := chartHeatNormalizedAmplitudeLinearJet A H x v r
  let U₂ := chartHeatNormalizedAmplitudeQuadraticJet A H x v r
  let E : ℂ := chartHeatNormalizedDiagonalExponential (A x) (A y) v r
  let E₀ : ℂ := chartHeatNormalizedDiagonalExponential (A x) (A x) v r
  let E₁ := chartHeatNormalizedExponentialLinearJet A x v r
  have hr : 0 ≤ ‖r‖ := norm_nonneg r
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hp0 : 0 ≤ p := le_trans zero_le_one hp
  have hrp : ‖r‖ ≤ p := by dsimp [p]; linarith
  have hG : 0 ≤ G := Real.exp_nonneg _
  have hβG : Real.exp (-β * ‖r‖ ^ 2) ≤ G := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right a β)) (sq_nonneg _)
  have hEn : ‖E‖ ≤ G := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (show 0 < chartHeatNormalizedDiagonalExponential (A x) (A y) v r from
        Real.exp_pos _)]
    exact chartHeatNormalizedDiagonalExponential_le
      ((min_le_left a β).trans (hAb x hx).1)
      ((min_le_left a β).trans (hAb y hy).1) hv r
  obtain ⟨hAx, hDA, hDDA, hD, hDD⟩ := hMb x hx
  obtain ⟨hU₁, hU₂⟩ := chartHeatNormalizedAmplitudeJets_norm_le
    hM hv hAx hDA hDDA hD hDD r
  have hU : ‖U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂‖ ≤
      CA * |δ| ^ 3 * p ^ 5 := hAmp x hx v hv r δ hy
  have hdist : ‖y - x‖ = |δ| * ‖r‖ := by
    simp only [y, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  obtain ⟨hEdiff, hEtaylor⟩ := hExp x hx y hy v hv r
  rw [hdist] at hEdiff hEtaylor
  have hEsub : ‖E - E₀‖ ≤ CE * |δ| * p ^ 3 * G := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ CE * ‖r‖ ^ 2 * Real.exp (-β * ‖r‖ ^ 2) * (|δ| * ‖r‖) := hEdiff
      _ = CE * |δ| * ‖r‖ ^ 3 * Real.exp (-β * ‖r‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hAδ : fderiv ℝ A x (y - x) = δ * fderiv ℝ A x r := by
    change fderiv ℝ A x ((x + δ • r) - x) = _
    rw [add_sub_cancel_left]
    simpa only [smul_eq_mul] using (fderiv ℝ A x).map_smul δ r
  have hE₁id : (δ : ℂ) * E₁ =
      (((-v * fderiv ℝ A x (y - x) * ‖r‖ ^ 2) *
        chartHeatNormalizedDiagonalExponential (A x) (A x) v r : ℝ) : ℂ) := by
    rw [hAδ]
    dsimp only [E₁, chartHeatNormalizedExponentialLinearJet]
    push_cast
    ring
  have hpoly : (‖r‖ ^ 2 + ‖r‖ ^ 4) * ‖r‖ ^ 2 ≤ 2 * p ^ 6 := by
    have h₄ : ‖r‖ ^ 4 ≤ p ^ 6 :=
      (pow_le_pow_left₀ hr hrp 4).trans (pow_le_pow_right₀ hp (by decide))
    have h₆ : ‖r‖ ^ 6 ≤ p ^ 6 := pow_le_pow_left₀ hr hrp 6
    nlinarith
  have hER : ‖E - E₀ - (δ : ℂ) * E₁‖ ≤
      2 * CE * |δ| ^ 2 * p ^ 6 * G := by
    rw [hE₁id, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ CE * (‖r‖ ^ 2 + ‖r‖ ^ 4) * Real.exp (-β * ‖r‖ ^ 2) *
          (|δ| * ‖r‖) ^ 2 := hEtaylor
      _ = CE * |δ| ^ 2 * ((‖r‖ ^ 2 + ‖r‖ ^ 4) * ‖r‖ ^ 2) *
          Real.exp (-β * ‖r‖ ^ 2) := by ring
      _ ≤ CE * |δ| ^ 2 * (2 * p ^ 6) * G := by gcongr
      _ = _ := by ring
  have hid : chartHeatNormalizedDiagonalNumerator A H x v r δ -
      (δ : ℂ) * chartHeatNormalizedDiagonalLinearJet A H x v r -
      (δ : ℂ) ^ 2 * chartHeatNormalizedDiagonalQuadraticJet A H x v r =
      ((U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂) * E +
        (δ : ℂ) * U₁ * (E - E₀ - (δ : ℂ) * E₁)) +
        (δ : ℂ) ^ 2 * U₂ * (E - E₀) := by
    rw [chartHeatNormalizedDiagonalNumerator_eq_amplitude]
    dsimp [U, U₁, U₂, E, E₀, E₁, y, chartHeatNormalizedDiagonalLinearJet,
      chartHeatNormalizedDiagonalQuadraticJet]
    ring
  have hp5 : p ^ 5 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  have hp7 : p ^ 7 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  have hp9 : p ^ 9 ≤ p ^ 10 := pow_le_pow_right₀ hp (by decide)
  rw [hid]
  calc
    _ ≤ ‖U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂‖ * ‖E‖ +
        |δ| * ‖U₁‖ * ‖E - E₀ - (δ : ℂ) * E₁‖ +
        |δ| ^ 2 * ‖U₂‖ * ‖E - E₀‖ := by
      have h := (norm_add_le
        ((U - (δ : ℂ) * U₁ - (δ : ℂ) ^ 2 * U₂) * E +
          (δ : ℂ) * U₁ * (E - E₀ - (δ : ℂ) * E₁))
        ((δ : ℂ) ^ 2 * U₂ * (E - E₀))).trans
          (add_le_add (norm_add_le _ _) le_rfl)
      simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] using h
    _ ≤ (CA * |δ| ^ 3 * p ^ 5) * G +
        |δ| * (2 * M ^ 2 * p ^ 3) * (2 * CE * |δ| ^ 2 * p ^ 6 * G) +
        |δ| ^ 2 * (2 * M ^ 2 * p ^ 4) * (CE * |δ| * p ^ 3 * G) := by gcongr
    _ = (CA * p ^ 5 + 4 * M ^ 2 * CE * p ^ 9 + 2 * M ^ 2 * CE * p ^ 7) *
        |δ| ^ 3 * G := by ring
    _ ≤ (CA * p ^ 10 + 4 * M ^ 2 * CE * p ^ 10 + 2 * M ^ 2 * CE * p ^ 10) *
        |δ| ^ 3 * G := by gcongr
    _ = _ := by ring


theorem exists_uniform_secondFrozenJetGaussianBounds
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ c > 0, ∃ B ≥ 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R,
      ∀ t : ℝ, 0 < t → ∀ p q : ℂ,
      ‖chartHeatSecondFrozenKernel (Fm.A υ) H x t p q‖ ≤
          B / t * Real.exp (-c * ‖p - q‖ ^ 2 / t) ∧
        ‖chartHeatSecondFrozenResidualJet (Fm.A υ) H x t p q‖ ≤
          C / (t * Real.sqrt t) * Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hb, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  let c := a / 2
  let P := chartHeatGaussianPolynomialConstant a 3
  let B := 1 / (Real.pi * b)
  let C := 2 * M ^ 2 * P / (Real.pi * b * a)
  have hc : 0 < c := half_pos ha
  have hP : 0 ≤ P := chartHeatGaussianPolynomialConstant_nonneg ha 3
  refine ⟨c, hc, B, by dsimp [B]; positivity, C, by dsimp [C]; positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hAb := hAb υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx t ht p q
  have hax : a ≤ A x := (hAb x hx).1
  have hhx : b ≤ H x := (hHb x hx).1
  have hAx : 0 < A x := ha.trans_le hax
  have hHx : 0 < H x := hb.trans_le hhx
  have hcAx : c ≤ A x := (by dsimp [c]; linarith : c ≤ a).trans hax
  have hQcoeff : (Real.pi * t * H x)⁻¹ ≤ B / t := by
    have hbase : 1 / (Real.pi * H x) ≤ B :=
      div_le_div_of_nonneg_left zero_le_one (mul_pos Real.pi_pos hb)
        (mul_le_mul_of_nonneg_left hhx Real.pi_pos.le)
    calc
      _ = (1 / (Real.pi * H x)) / t := by
        field_simp [Real.pi_ne_zero, hHx.ne', ht.ne']
        <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right hbase ht.le
  have hQexp : Real.exp (-(A x / t) * ‖p - q‖ ^ 2) ≤
      Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (-A x / t) * ‖p - q‖ ^ 2 := by ring
      _ ≤ (-c / t) * ‖p - q‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (neg_le_neg hcAx) ht.le) (sq_nonneg _)
      _ = _ := by ring
  constructor
  · simp only [chartHeatSecondFrozenKernel, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (by positivity : 0 < Real.pi * t * H x),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul hQcoeff hQexp (Real.exp_nonneg _) (by dsimp [B]; positivity)
  · let τ := Real.sqrt t
    let r := τ⁻¹ • (p - q)
    have hτ : 0 < τ := Real.sqrt_pos.mpr ht
    have hτ2 : τ ^ 2 = t := Real.sq_sqrt ht.le
    have hτ3 : τ ^ 3 = t * τ := by rw [pow_succ, hτ2]
    have hn : ‖r‖ ^ 2 = ‖p - q‖ ^ 2 / t := by
      dsimp only [r]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hτ, mul_pow, inv_pow, hτ2]
      ring
    have hs := chartHeatSecondFrozenResidualJet_rescale hτ.ne' hAx.ne' hHx.ne' p q
    rw [hτ2] at hs
    rw [hs]
    change ‖(((Real.pi * H x * A x * τ ^ 3)⁻¹ : ℝ) : ℂ) *
      chartHeatNormalizedAmplitudeLinearJet A H x 0 r *
        (Real.exp (-A x * ‖r‖ ^ 2) : ℂ)‖ ≤ _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (by positivity : 0 < Real.pi * H x * A x * τ ^ 3),
      abs_of_pos (Real.exp_pos _)]
    obtain ⟨hAv, hDA, hDDA, hD, hDD⟩ := hMb x hx
    have hU := (chartHeatNormalizedAmplitudeJets_norm_le hM
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
      hAv hDA hDDA hD hDD r).1
    have hsmall : Real.exp (-A x * ‖r‖ ^ 2) ≤ Real.exp (-a * ‖r‖ ^ 2) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hax) (sq_nonneg _))
    have habsorb : (1 + ‖r‖) ^ 3 * Real.exp (-a * ‖r‖ ^ 2) ≤
        P * Real.exp (-c * ‖r‖ ^ 2) := chartHeatGaussianPolynomial_absorb ha 3 r
    have hbase : 2 * M ^ 2 * P / (Real.pi * H x * A x) ≤ C := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hhx Real.pi_pos.le) hax
        ha.le (by positivity)
    have hcoeff : (Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2 * P) ≤
        C / (t * τ) := by
      calc
        _ = (2 * M ^ 2 * P / (Real.pi * H x * A x)) / (t * τ) := by
          rw [hτ3]
          field_simp [Real.pi_ne_zero, hHx.ne', hAx.ne', ht.ne', hτ.ne']
          <;> ring
        _ ≤ _ := div_le_div_of_nonneg_right hbase (mul_nonneg ht.le hτ.le)
    have hexp : Real.exp (-c * ‖r‖ ^ 2) = Real.exp (-c * ‖p - q‖ ^ 2 / t) := by
      rw [hn]
      congr 1
      ring
    calc
      _ ≤ (Real.pi * H x * A x * τ ^ 3)⁻¹ *
          (2 * M ^ 2 * (1 + ‖r‖) ^ 3) * Real.exp (-a * ‖r‖ ^ 2) := by gcongr
      _ = ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2)) *
          ((1 + ‖r‖) ^ 3 * Real.exp (-a * ‖r‖ ^ 2)) := by ring
      _ ≤ ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2)) *
          (P * Real.exp (-c * ‖r‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left habsorb (by positivity)
      _ = ((Real.pi * H x * A x * τ ^ 3)⁻¹ * (2 * M ^ 2 * P)) *
          Real.exp (-c * ‖r‖ ^ 2) := by ring
      _ ≤ (C / (t * τ)) * Real.exp (-c * ‖r‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
      _ = _ := by rw [hexp]


theorem exists_uniform_secondAmplitudeNormBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v : ℝ, 0 < v → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledAmplitude (Fm.A υ) H x ε v p q‖ ≤
          C * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) ∧
        ‖chartHeatSecondLinearAmplitude (Fm.A υ) H x v p q‖ ≤
          C * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨2 * M ^ 2, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  intro x hx ε hε v hv p q hp hq
  have hdiff : x + ε • p - (x + ε • q) = ε • (p - q) := by
    rw [smul_sub]
    abel
  have hLip : |A (x + ε • p) - A (x + ε • q)| ≤ M * (ε * ‖p - q‖) := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun z hz => (hMb z hz).2.1) (convex_closedBall z₀ R) hq hp
    simpa only [Real.norm_eq_abs, hdiff, norm_smul, abs_of_pos hε] using h
  have hf : |(A (x + ε • p) - A (x + ε • q)) / ε| ≤ M * ‖p - q‖ := by
    rw [abs_div, abs_of_pos hε]
    apply (div_le_iff₀ hε).mpr
    simpa only [mul_assoc, mul_comm ε ‖p - q‖] using hLip
  have hf₀ : |fderiv ℝ A x (p - q)| ≤ M * ‖p - q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMb x hx).2.1 (norm_nonneg _))
  have hvar := chartHeatSecondAmplitude_bound hM
    (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb _ hq).1 (hMb _ hp).2.2.2.1 hf
  have hlin := chartHeatSecondAmplitude_bound hM
    (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb x hx).1 (hMb x hx).2.2.2.1 hf₀
  have hid : 2 * M ^ 2 * ‖p - q‖ * (1 / v + ‖p - q‖ ^ 2 / v ^ 2) =
      2 * M ^ 2 * (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by ring
  exact ⟨hvar.trans_eq hid, hlin.trans_eq hid⟩


theorem exists_uniform_secondAmplitudeVariationBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z)
    {z₀ : ℂ} {R : ℝ} (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ v : ℝ, 0 < v → ∀ p q : ℂ,
      x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      ‖chartHeatSecondRescaledAmplitude (Fm.A υ) H x ε v p q -
          chartHeatSecondLinearAmplitude (Fm.A υ) H x v p q‖ ≤
        C * ε * (1 + ‖p‖ + ‖q‖) *
          (‖p - q‖ / v + ‖p - q‖ ^ 3 / v ^ 2) := by
  obtain ⟨L, hL, hjet⟩ := exists_uniform_twoPointMetricJetBound Fm hH hHpos hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  have hDD (z : ℂ) (hz : z ∈ closedBall z₀ R) :
      DifferentiableAt ℝ (chartHeatLogMetricDerivative H) z :=
    (contDiffAt_chartHeatLogMetricDerivative
      (hH.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz)))
      (hHpos z (hKΩ hz)).ne').differentiableAt (by simp)
  refine ⟨2 * L * M + 2 * M ^ 2, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hjet := hjet υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  have hALip (x z : ℂ) (hx : x ∈ closedBall z₀ R) (hz : z ∈ closedBall z₀ R) :
      |A z - A x| ≤ M * ‖z - x‖ := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hDA
        (fun w hw => (hMb w hw).2.1) (convex_closedBall z₀ R) hx hz
  have hDLip (x z : ℂ) (hx : x ∈ closedBall z₀ R) (hz : z ∈ closedBall z₀ R) :
      ‖chartHeatLogMetricDerivative H z - chartHeatLogMetricDerivative H x‖ ≤
        M * ‖z - x‖ :=
    Convex.norm_image_sub_le_of_norm_fderiv_le hDD
      (fun w hw => (hMb w hw).2.2.2.2) (convex_closedBall z₀ R) hx hz
  intro x hx ε hε v hv p q hp hq
  let S := 1 + ‖p‖ + ‖q‖
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hpS : ‖p‖ ≤ S := by dsimp [S]; linarith [norm_nonneg q]
  have hqS : ‖q‖ ≤ S := by dsimp [S]; linarith [norm_nonneg p]
  have hρ : 0 ≤ ‖p - q‖ := norm_nonneg _
  have hρS : ‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖ ≤ 2 * S * ‖p - q‖ := by
    have h := norm_sub_le p q
    dsimp [S]
    nlinarith [norm_nonneg p, norm_nonneg q]
  have hdisp (r : ℂ) : ‖x + ε • r - x‖ = ε * ‖r‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
  have hf : |(A (x + ε • p) - A (x + ε • q)) / ε - fderiv ℝ A x (p - q)| ≤
      (2 * L) * ε * S * ‖p - q‖ := by
    calc
      _ ≤ L * ε * (‖p - q‖ ^ 2 + ‖q‖ * ‖p - q‖) := hjet x hx ε hε p q hp hq
      _ ≤ L * ε * (2 * S * ‖p - q‖) :=
        mul_le_mul_of_nonneg_left hρS (mul_nonneg hL hε.le)
      _ = _ := by ring
  have hba : |A (x + ε • q) - A x| ≤ M * ε * S := by
    calc
      _ ≤ M * ‖x + ε • q - x‖ := hALip x _ hx hq
      _ = M * (ε * ‖q‖) := by rw [hdisp]
      _ ≤ M * (ε * S) := by gcongr
      _ = _ := by ring
  have hDDiff : ‖chartHeatLogMetricDerivative H (x + ε • p) -
      chartHeatLogMetricDerivative H x‖ ≤ M * ε * S := by
    calc
      _ ≤ M * ‖x + ε • p - x‖ := hDLip x _ hx hp
      _ = M * (ε * ‖p‖) := by rw [hdisp]
      _ ≤ M * (ε * S) := by gcongr
      _ = _ := by ring
  have hf₀ : |fderiv ℝ A x (p - q)| ≤ M * ‖p - q‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hMb x hx).2.1 hρ)
  have h := chartHeatSecondAmplitude_difference_bound hM (by positivity : 0 ≤ 2 * L)
    hε.le hS (by positivity : 0 ≤ 1 / v) (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v ^ 2)
    (hMb x hx).1 (hMb _ hq).1 (hMb _ hp).2.2.2.1 hf₀ hf hba hDDiff
  change ‖chartHeatSecondRescaledAmplitude A H x ε v p q -
      chartHeatSecondLinearAmplitude A H x v p q‖ ≤ _ at h
  calc
    _ ≤ ((2 * L) * M + 2 * M ^ 2) * ε * S * ‖p - q‖ *
        (1 / v + ‖p - q‖ ^ 2 / v ^ 2) := h
    _ = _ := by dsimp only [S]; ring


theorem exists_uniform_secondExponentialVariationBound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ α > 0, ∃ C ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R, ∀ ε : ℝ, 0 < ε →
      ∀ u v w : ℝ, 0 < u → 0 < v → 0 < w → u ≤ 1 → w ≤ 1 →
      ∀ p q : ℂ, x + ε • p ∈ closedBall z₀ R → x + ε • q ∈ closedBall z₀ R →
      chartHeatSecondMetricExponential (Fm.A υ) x ε u v w p q ≤
          Real.exp (-α * chartHeatSecondGaussianEnergy u v w p q) ∧
        |chartHeatSecondMetricExponential (Fm.A υ) x ε u v w p q -
          Real.exp (-(Fm.A υ) x * chartHeatSecondGaussianEnergy u v w p q)| ≤
          C * ε * (1 + Real.sqrt (chartHeatSecondGaussianEnergy u v w p q)) ^ 3 *
            Real.exp (-α * chartHeatSecondGaussianEnergy u v w p q) := by
  obtain ⟨α, hα, Amax, hαmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨α, hα, 2 * M, by positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hAb := hAb υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  have hDA (z : ℂ) (hz : z ∈ closedBall z₀ R) : DifferentiableAt ℝ A z :=
    (hA.contDiffAt (Ω.isOpen.mem_nhds (hKΩ hz))).differentiableAt (by simp)
  intro x hx ε hε u v w hu hv hw hu1 hw1 p q hp hq
  let E := chartHeatSecondGaussianEnergy u v w p q
  let F := A (x + ε • p) * (‖p‖ ^ 2 / u) +
    A (x + ε • q) * (‖p - q‖ ^ 2 / v) + A x * (‖q‖ ^ 2 / w)
  obtain ⟨hE, hEu, hEv, hEw⟩ := chartHeatSecondGaussianEnergy_components hu hv hw p q
  obtain ⟨hpE, hqE, hdE, hwE⟩ := chartHeatSecondGaussianEnergy_norms hu hv hw hu1 hw1 p q
  have hF : α * E ≤ F := by
    dsimp only [E, F, chartHeatSecondGaussianEnergy]
    calc
      _ = α * (‖p‖ ^ 2 / u) + α * (‖p - q‖ ^ 2 / v) + α * (‖q‖ ^ 2 / w) := by ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right (hAb _ hp).1 (by positivity))
          (mul_le_mul_of_nonneg_right (hAb _ hq).1 (by positivity)))
        (mul_le_mul_of_nonneg_right (hAb x hx).1 (by positivity))
  have hbase : α * E ≤ A x * E := mul_le_mul_of_nonneg_right (hAb x hx).1 hE
  have hLip (r : ℂ) (hr : x + ε • r ∈ closedBall z₀ R) :
      |A (x + ε • r) - A x| ≤ M * ε * ‖r‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le hDA
      (fun z hz => (hMb z hz).2.1) (convex_closedBall z₀ R) hx hr
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, abs_of_pos hε,
      mul_assoc] using h
  have hid : F - A x * E =
      (A (x + ε • p) - A x) * (‖p‖ ^ 2 / u) +
        (A (x + ε • q) - A x) * (‖p - q‖ ^ 2 / v) := by
    dsimp only [F, E, chartHeatSecondGaussianEnergy]
    ring
  have hdiff : |F - A x * E| ≤ 2 * M * ε * (1 + Real.sqrt E) ^ 3 := by
    rw [hid]
    calc
      _ ≤ |(A (x + ε • p) - A x) * (‖p‖ ^ 2 / u)| +
          |(A (x + ε • q) - A x) * (‖p - q‖ ^ 2 / v)| := abs_add_le _ _
      _ = |A (x + ε • p) - A x| * (‖p‖ ^ 2 / u) +
          |A (x + ε • q) - A x| * (‖p - q‖ ^ 2 / v) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖p‖ ^ 2 / u),
          abs_of_nonneg (by positivity : 0 ≤ ‖p - q‖ ^ 2 / v)]
      _ ≤ (M * ε * ‖p‖) * (‖p‖ ^ 2 / u) +
          (M * ε * ‖q‖) * (‖p - q‖ ^ 2 / v) := by gcongr <;> apply hLip <;> assumption
      _ ≤ (M * ε * Real.sqrt E) * E + (M * ε * Real.sqrt E) * E := by gcongr
      _ = (2 * M * ε) * (Real.sqrt E) ^ 3 := by
        calc
          _ = (2 * M * ε) * (Real.sqrt E * E) := by ring
          _ = _ := congrArg (fun z : ℝ => (2 * M * ε) * z) (by
            calc
              Real.sqrt E * E = Real.sqrt E * (Real.sqrt E) ^ 2 := by rw [Real.sq_sqrt hE]
              _ = (Real.sqrt E) ^ 3 := by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg E) (by linarith) 3) (by positivity)
  refine ⟨?_, ?_⟩
  · change Real.exp (-F) ≤ Real.exp (-α * E)
    apply Real.exp_le_exp.mpr
    nlinarith
  · have h := chartHeatScalarExponential_sub_le (k := 1) zero_le_one hbase hF
    simp only [one_mul, neg_mul] at h
    change |Real.exp (-F) - Real.exp (-A x * E)| ≤ _
    calc
      _ ≤ Real.exp (-α * E) * |F - A x * E| := by simpa only [neg_mul] using h
      _ ≤ Real.exp (-α * E) * (2 * M * ε * (1 + Real.sqrt E) ^ 3) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ = _ := by ring


theorem exists_uniform_firstDiagonalJetIntegrand_bound
    {Ω : Opens ℂ} {H : ℂ → ℝ} (Fm : UniformHeat.PlaneFamily Ω) (hH : ContDiffOn ℝ ∞ H Ω) (hHpos : ∀ z ∈ Ω, 0 < H z) {z₀ : ℂ} {R : ℝ}
    (hKΩ : closedBall z₀ R ⊆ Ω) :
    ∃ a > 0, ∃ C₁ ≥ 0, ∃ C₂ ≥ 0,∀ υ (hυ : υ ∈ Icc (0 : ℝ) 1), ∀ x ∈ closedBall z₀ R,
      ∀ ε : ℝ, 0 < ε → ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r : ℂ,
      ‖chartHeatFirstDiagonalJetIntegrand (Fm.A υ) H x ε v r‖ ≤
        (C₁ / ε * (Real.sqrt v)⁻¹ + C₂) *
          ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
  obtain ⟨a, ha, Amax, haAmax, hAb⟩ := Fm.exists_uniform_weight_bounds (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨b, hb, Hmax, hbHmax, hHb⟩ := exists_positive_chart_weight_bounds
    hH.continuousOn hHpos (isCompact_closedBall z₀ R) hKΩ
  obtain ⟨M, hM, hMb⟩ := Fm.exists_uniform_metricJetBounds hH hHpos hKΩ
  let C₁ := 2 * M ^ 2 / (Real.pi ^ 2 * b)
  let C₂ := 4 * M ^ 3 / (Real.pi ^ 2 * b)
  have hM0 : 0 ≤ M := by linarith
  refine ⟨a, ha, C₁, by dsimp [C₁]; positivity,
    C₂, by dsimp [C₂]; positivity, fun υ hυ => ?_⟩
  have hA := Fm.smooth υ
  have hApos := Fm.pos υ hυ
  have hAb := hAb υ hυ
  have hMb := hMb υ hυ
  set A := Fm.A υ with hAdef
  intro x hx ε hε v hv r
  obtain ⟨hxA, hxDA, hxDDA, hxD, hxDD⟩ := hMb x hx
  have hHx := hHpos x (hKΩ hx)
  have hden : 0 < Real.pi ^ 2 * H x * ε := by positivity
  have hE : Real.exp (-A x * ‖r‖ ^ 2) ≤ Real.exp (-a * ‖r‖ ^ 2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (neg_le_neg (hAb x hx).1) (sq_nonneg _)
  have hp : (1 + ‖r‖) ^ 3 ≤ (1 + ‖r‖) ^ 6 :=
    pow_le_pow_right₀ (by linarith [norm_nonneg r]) (by decide)
  have hlincoef : |Real.sqrt (v * (1 - v)) / (Real.pi ^ 2 * H x * ε * v)| ≤
      (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt v)⁻¹ := by
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (mul_nonneg hden.le hv.1.le))]
    calc
      _ = (Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt (v * (1 - v)) / v) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne', hv.1.ne']
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (chartHeatNormalizedLinearTimeFactor_le hv.1)
        (inv_nonneg.mpr hden.le)
  have hlinconst : 2 * M ^ 2 / (Real.pi ^ 2 * H x) ≤ C₁ :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hHb x hx).1 (sq_nonneg _))
  have hlin : ‖chartHeatFirstDiagonalLinearIntegrand A H x ε v r‖ ≤
      (C₁ / ε * (Real.sqrt v)⁻¹) *
        ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
    unfold chartHeatFirstDiagonalLinearIntegrand
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ ((Real.pi ^ 2 * H x * ε)⁻¹ * (Real.sqrt v)⁻¹) *
          (2 * M ^ 2 * (1 + ‖r‖) ^ 3 * Real.exp (-A x * ‖r‖ ^ 2)) :=
        mul_le_mul hlincoef (norm_chartHeatNormalizedDiagonalLinearJet_le hM
          ⟨hv.1.le, hv.2.le⟩ hxA hxDA hxDDA hxD hxDD r) (norm_nonneg _) (by positivity)
      _ = ((2 * M ^ 2 / (Real.pi ^ 2 * H x)) / ε * (Real.sqrt v)⁻¹) *
          ((1 + ‖r‖) ^ 3 * Real.exp (-A x * ‖r‖ ^ 2)) := by
        field_simp [Real.pi_ne_zero, hHx.ne', hε.ne']
        <;> ring
      _ ≤ _ := by gcongr
  have hquadcoef : |(1 - v) / (Real.pi ^ 2 * H x)| ≤ (Real.pi ^ 2 * H x)⁻¹ := by
    rw [abs_div, abs_of_pos (by positivity : 0 < Real.pi ^ 2 * H x),
      abs_of_pos (sub_pos.mpr hv.2)]
    simpa only [one_div] using div_le_div_of_nonneg_right
      (show 1 - v ≤ 1 by linarith [hv.1]) (by positivity : 0 ≤ Real.pi ^ 2 * H x)
  have hquadconst : 4 * M ^ 3 / (Real.pi ^ 2 * H x) ≤ C₂ :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (hHb x hx).1 (sq_nonneg _))
  have hquad : ‖(((1 - v) / (Real.pi ^ 2 * H x) : ℝ) : ℂ) *
        chartHeatNormalizedDiagonalQuadraticJet A H x v r‖ ≤
      C₂ * ((1 + ‖r‖) ^ 6 * Real.exp (-a * ‖r‖ ^ 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (Real.pi ^ 2 * H x)⁻¹ *
          (4 * M ^ 3 * (1 + ‖r‖) ^ 6 * Real.exp (-A x * ‖r‖ ^ 2)) :=
        mul_le_mul hquadcoef (norm_chartHeatNormalizedDiagonalQuadraticJet_le hM
          ⟨hv.1.le, hv.2.le⟩ hxA hxDA hxDDA hxD hxDD r) (norm_nonneg _) (by positivity)
      _ = (4 * M ^ 3 / (Real.pi ^ 2 * H x)) *
          ((1 + ‖r‖) ^ 6 * Real.exp (-A x * ‖r‖ ^ 2)) := by ring
      _ ≤ _ := by gcongr
  exact (norm_add_le _ _).trans ((add_le_add hlin hquad).trans_eq (by ring))

end ArithCoh.Archimedean
