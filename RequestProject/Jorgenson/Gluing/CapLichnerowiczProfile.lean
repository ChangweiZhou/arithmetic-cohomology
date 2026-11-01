module

public import RequestProject.Jorgenson.Gluing.GateCleanupCapProfile

/-!
# The convex cap in the cylinder variable `s = log|z|`

For the convex cap profile `ρ = capProfile' δ` (`GateCleanupCapProfile.lean`) write the metric in
the holomorphic cylinder coordinate `ζ = log z = s + iθ`:

  `ρ |dz|² = e^{2φ(s)} |dζ|²`,  `e^{2φ(s)} = |z|² ρ(z)` at `|z| = e^s`

(`exp_two_capPhi`). With `τ(s) = e^{2s}/δ²` and `g = capLog`,

  `φ(s) = s + g(τ)/2 - log δ`,  `φ' = 1 + τ g'(τ)`,  `φ'' = 2τ (τ g''(τ) + g'(τ))`

(`capPhi_hasDerivAt`, `capPhiD_hasDerivAt`). By the concavity identity `capLog_radial_nonpos`,
`φ'' ≤ 0` (`capPhiDD_nonpos`): `φ` is concave in `s`. This is the same fact as
`capProfile'_laplacian_log_nonpos`, since `φ'' = (|z|²/2) Δ_eucl log ρ`
(`capPhiDD_eq_laplacian`), and the Gaussian curvature is `K = -φ'' e^{-2φ}`
(`capProfile'_curvature_eq`).

On the flat cylinder `e^{2s} ≥ 2δ²` one has `φ = 0` and `φ' = 0` (`capPhi_cyl`, `capPhiD_cyl`); on
the round cap `e^{2s} ≤ δ²`, `φ' = 1/(τ+1)` and `e^{s-φ} = δ e^{-g(τ)/2}` with
`g(τ) = C - log(τ+1)` (`capPhiD_cap`, `exp_sub_capPhi`), which give the tip behaviour.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean

/-- The normalized variable `τ(s) = e^{2s}/δ²` (`= |z|²/δ²` at `|z| = e^s`). -/
def capTau (δ s : ℝ) : ℝ := Real.exp (2 * s) / δ ^ 2

theorem capTau_pos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 < capTau δ s :=
  div_pos (Real.exp_pos _) (pow_pos hδ 2)

theorem capTau_hasDerivAt (δ s : ℝ) : HasDerivAt (capTau δ) (2 * capTau δ s) s := by
  have h := (((hasDerivAt_id s).const_mul 2).exp).div_const (δ ^ 2)
  unfold capTau
  convert h using 1
  simp only [id, mul_one]
  ring

theorem capTau_tendsto_atBot (δ : ℝ) : Tendsto (capTau δ) atBot (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => 2 * s) atBot atBot :=
    tendsto_id.const_mul_atBot (by norm_num)
  have := (Real.tendsto_exp_atBot.comp h).div_const (δ ^ 2)
  simpa [capTau, Function.comp_def] using this

/-- The conformal factor `φ(s) = s + g(τ(s))/2 - log δ` of the cap in the cylinder variable. -/
def capPhi (δ s : ℝ) : ℝ := s + capLog (capTau δ s) / 2 - Real.log δ

/-- `φ'(s) = 1 + τ g'(τ)`. -/
def capPhiD (δ s : ℝ) : ℝ := 1 + capTau δ s * capLogD (capTau δ s)

/-- `φ''(s) = 2τ (τ g''(τ) + g'(τ))`. -/
def capPhiDD (δ s : ℝ) : ℝ :=
  2 * capTau δ s * (capTau δ s * capLogDD (capTau δ s) + capLogD (capTau δ s))

theorem capPhi_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (capPhi δ) (capPhiD δ s) s := by
  have hτ : -1 < capTau δ s := by linarith [capTau_pos hδ s]
  have h := (capLog_hasDerivAt hτ).comp s (capTau_hasDerivAt δ s)
  have h2 := ((hasDerivAt_id s).add (h.div_const 2)).sub_const (Real.log δ)
  unfold capPhi capPhiD
  convert h2 using 1
  ring

theorem capPhiD_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (capPhiD δ) (capPhiDD δ s) s := by
  have hτ : -1 < capTau δ s := by linarith [capTau_pos hδ s]
  have h := (capLogD_hasDerivAt hτ).comp s (capTau_hasDerivAt δ s)
  have h2 := ((capTau_hasDerivAt δ s).mul h).const_add 1
  unfold capPhiD capPhiDD
  convert h2 using 1
  simp only [Function.comp_def]
  ring

/-- **Concavity of the cap in the cylinder variable**: `φ'' ≤ 0` everywhere. -/
theorem capPhiDD_nonpos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : capPhiDD δ s ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (by linarith [capTau_pos hδ s])
    (capLog_radial_nonpos (capTau_pos hδ s).le)

theorem capTau_eq_of_norm {δ s : ℝ} {z : ℂ} (hz : ‖z‖ = Real.exp s) :
    capTau δ s = ‖z‖ ^ 2 / δ ^ 2 := by
  rw [capTau, hz, ← Real.exp_nat_mul]
  norm_num

/-- `e^{2φ(s)} = |z|² ρ(z)` at `|z| = e^s`: `ρ|dz|² = e^{2φ}|dζ|²`, `ζ = log z`. -/
theorem exp_two_capPhi {δ s : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = Real.exp s) :
    Real.exp (2 * capPhi δ s) = ‖z‖ ^ 2 * capProfile' δ z := by
  have hz2 : ‖z‖ ^ 2 = Real.exp (2 * s) := by rw [hz, ← Real.exp_nat_mul]; norm_num
  rw [capProfile', ← capTau_eq_of_norm hz, hz2, capPhi,
    show 2 * (s + capLog (capTau δ s) / 2 - Real.log δ) =
      2 * s + capLog (capTau δ s) - 2 * Real.log δ by ring,
    Real.exp_sub, Real.exp_add, show 2 * Real.log δ = Real.log (δ ^ 2) by
      rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hδ 2)]
  ring

/-- `φ'' = (|z|²/2) Δ_eucl log ρ` at `|z| = e^s`. -/
theorem capPhiDD_eq_laplacian {δ s : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = Real.exp s) :
    capPhiDD δ s =
      ‖z‖ ^ 2 / 2 * chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z := by
  rw [capProfile'_laplacian_log hδ, ← capTau_eq_of_norm hz, capPhiDD]
  have hτ : ‖z‖ ^ 2 = capTau δ s * δ ^ 2 := by
    rw [capTau_eq_of_norm hz]; field_simp
  rw [hτ]
  field_simp
  ring

/-- **Curvature in the cylinder variable**: `K = -Δ_eucl log ρ/(2ρ) = -φ'' e^{-2φ}`. -/
theorem capProfile'_curvature_eq {δ s : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : ‖z‖ = Real.exp s) :
    -chartHeatMetricJetLaplacian (fun w => Real.log (capProfile' δ w)) z /
        (2 * capProfile' δ z) =
      -capPhiDD δ s * Real.exp (-(2 * capPhi δ s)) := by
  have hz0 : 0 < ‖z‖ := by rw [hz]; exact Real.exp_pos s
  have hρ := capProfile'_pos hδ z
  rw [capPhiDD_eq_laplacian hδ hz, Real.exp_neg, exp_two_capPhi hδ hz]
  field_simp

/-- On the flat cylinder `e^{2s} ≥ 2δ²`: `φ = 0`. -/
theorem capPhi_cyl {δ s : ℝ} (hδ : 0 < δ) (h : 2 ≤ capTau δ s) : capPhi δ s = 0 := by
  rw [capPhi, capLog_cyl h, capTau, Real.log_div (Real.exp_pos _).ne' (pow_pos hδ 2).ne',
    Real.log_exp, Real.log_pow]
  push_cast
  ring

/-- On the flat cylinder `e^{2s} ≥ 2δ²`: `φ' = 0`. -/
theorem capPhiD_cyl {δ s : ℝ} (h : 2 ≤ capTau δ s) : capPhiD δ s = 0 := by
  have h0 : 0 < capTau δ s := by linarith
  have h1 : capTau δ s + 1 ≠ 0 := by linarith
  rw [capPhiD, capLogD, capIntegrand, capCut_one h]
  field_simp
  ring

/-- On the round cap `e^{2s} ≤ δ²`: `φ' = 1/(τ + 1)`, so `1 - φ' = τ/(τ+1)`. -/
theorem capPhiD_cap {δ s : ℝ} (hδ : 0 < δ) (h : capTau δ s ≤ 1) :
    capPhiD δ s = 1 / (capTau δ s + 1) := by
  have h1 : capTau δ s + 1 ≠ 0 := by linarith [capTau_pos hδ s]
  rw [capPhiD, capLogD, capIntegrand_zero h]
  field_simp
  ring

/-- `e^{s - φ(s)} = δ e^{-g(τ)/2}`. -/
theorem exp_sub_capPhi {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    Real.exp (s - capPhi δ s) = δ * Real.exp (-(capLog (capTau δ s) / 2)) := by
  rw [capPhi, show s - (s + capLog (capTau δ s) / 2 - Real.log δ) =
    Real.log δ + -(capLog (capTau δ s) / 2) by ring, Real.exp_add, Real.exp_log hδ]

/-- On the round cap, `e^{s-φ(s)} ≤ δ e^{(log 2 - C)/2}` (bounded at the tip). -/
theorem exp_sub_capPhi_le {δ s : ℝ} (hδ : 0 < δ) (h : capTau δ s ≤ 1) :
    Real.exp (s - capPhi δ s) ≤ δ * Real.exp ((Real.log 2 - capConst) / 2) := by
  rw [exp_sub_capPhi hδ]
  have hτ := capTau_pos hδ s
  have hl : Real.log (capTau δ s + 1) ≤ Real.log 2 :=
    Real.log_le_log (by linarith) (by linarith)
  apply mul_le_mul_of_nonneg_left _ hδ.le
  apply Real.exp_le_exp.mpr
  rw [capLog_cap h]
  linarith

end ArithCoh.Jorgenson.Gluing
