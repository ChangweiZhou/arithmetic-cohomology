module

public import RequestProject.Archimedean.ChartScalarAdjointCovariance
public import RequestProject.Archimedean.ChartWirtingerLaplacian
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Congr

/-!
# Local harmonicity after division by an analytic unit coefficient

If `dbar s = star Q / H`, `Q` and the nonvanishing unit coefficient `e` are
analytic, and the actual unit-length identity is `H * star e * e = 1`, then
`dbar (s / e) = star (Q * e)`. The complementary Wirtinger derivative is
therefore zero. The existing, literal Hessian-trace Laplacian identity
then proves `localEuclideanLaplacian (s / e) = 0`.

Every identity is local on the supplied open set. No off-open behavior of
the totalized functions is assumed, and no harmonicity premise is introduced.
-/

@[expose] public noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- Equality in a neighborhood suffices for the literal anti-holomorphic
derivative; values outside that neighborhood are immaterial. -/
theorem localDbar_congr_nhds {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) : localDbar f z = localDbar g z := by
  unfold localDbar
  rw [h.fderiv_eq]

/-- The complementary derivative has the same genuinely local congruence. -/
theorem localDpartial_congr_nhds {f g : ℂ → ℂ} {z : ℂ}
    (h : f =ᶠ[𝓝 z] g) : localDpartial f z = localDpartial g z := by
  unfold localDpartial
  rw [h.fderiv_eq]

/-- The conjugate of a genuinely complex-differentiable function has zero
complementary Wirtinger derivative. -/
theorem localDpartial_star_of_hasDerivAt {g : ℂ → ℂ} {z a : ℂ}
    (hg : HasDerivAt g a z) :
    localDpartial (fun w => star (g w)) z = 0 := by
  have hstar : DifferentiableAt ℝ (fun w => star (g w)) z :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      hg.complexToReal_fderiv).differentiableAt
  calc
    localDpartial (fun w => star (g w)) z =
        star (localDbar (fun w => star (star (g w))) z) :=
      localDpartial_eq_star_localDbar_star hstar
    _ = star (localDbar g z) := by simp only [star_star]
    _ = 0 := by rw [localDbar_of_hasDerivAt hg, star_zero]

/-- An anti-holomorphic right-hand side for `dbar f` yields zero literal
Euclidean Laplacian. The open-set equality is promoted to a neighborhood
equality before taking the complementary derivative. -/
theorem localEuclideanLaplacian_eq_zero_of_localDbar_eqOn_star_analytic
    {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f U) (hg : AnalyticOnNhd ℂ g U)
    (hfg : EqOn (localDbar f) (fun w => star (g w)) U)
    {z : ℂ} (hz : z ∈ U) : localEuclideanLaplacian f z = 0 := by
  have hfg_nhds : localDbar f =ᶠ[𝓝 z] (fun w => star (g w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hfg hw
  have hzero : localDpartial (localDbar f) z = 0 := by
    rw [localDpartial_congr_nhds hfg_nhds]
    exact localDpartial_star_of_hasDerivAt (hg z hz).differentiableAt.hasDerivAt
  have hquarter : (1 / 4 : ℂ) * localEuclideanLaplacian f z = 0 := by
    rw [← localDpartial_localDbar_eq_quarter_laplacian
      (hf.contDiffAt (hU.mem_nhds hz))]
    exact hzero
  exact (mul_eq_zero.mp hquarter).resolve_left (by norm_num)

/-- Dividing a real-differentiable function by a nonvanishing analytic
coefficient contributes only the quotient of its anti-holomorphic derivative. -/
theorem localDbar_div_of_analyticAt {s e : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (he : AnalyticAt ℂ e z) (he0 : e z ≠ 0) :
    localDbar (fun w => s w / e w) z = localDbar s z / e z := by
  have hei : AnalyticAt ℂ (fun w => (e w)⁻¹) z := he.inv he0
  calc
    localDbar (fun w => s w / e w) z =
        localDbar (fun w => s w * (e w)⁻¹) z :=
      localDbar_congr_nhds
        (Filter.Eventually.of_forall fun w => div_eq_mul_inv (s w) (e w))
    _ = localDbar s z * (e z)⁻¹ :=
      localDbar_mul_of_hasDerivAt hs hei.differentiableAt.hasDerivAt
    _ = localDbar s z / e z := (div_eq_mul_inv _ _).symm

/-- Algebraic cancellation uses the actual unit-length identity. In
particular the weight is proved nonzero, rather than assumed independently. -/
theorem unitMetric_div_unitCoefficient {H e Q : ℂ}
    (he : e ≠ 0) (hunit : H * star e * e = 1) :
    (star Q / H) / e = star (Q * e) := by
  have hH : H ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_ne_one] at hunit
  have hinv : H⁻¹ = star e * e :=
    (mul_eq_one_iff_inv_eq₀ hH).mp (by simpa only [mul_assoc] using hunit)
  calc
    (star Q / H) / e = star Q * (star e * e) * e⁻¹ := by
      rw [div_eq_mul_inv, div_eq_mul_inv, hinv]
    _ = (star Q * star e) * (e * e⁻¹) := by ring
    _ = star Q * star e := by rw [mul_inv_cancel₀ he, mul_one]
    _ = star (Q * e) := (star_mul' Q e).symm

/-- The precise first-order quotient equation on the original open set. -/
theorem localDbar_div_eqOn_star_mul_of_unitMetric
    {U : Set ℂ} (hU : IsOpen U) {s e Q H : ℂ → ℂ}
    (hs : ContDiffOn ℝ 2 s U) (he : AnalyticOnNhd ℂ e U)
    (he0 : ∀ z ∈ U, e z ≠ 0)
    (hunit : ∀ z ∈ U, H z * star (e z) * e z = 1)
    (hsQ : EqOn (localDbar s) (fun z => star (Q z) / H z) U) :
    EqOn (localDbar (fun z => s z / e z)) (fun z => star (Q z * e z)) U := by
  intro z hz
  rw [localDbar_div_of_analyticAt
    ((hs.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num))
    (he z hz) (he0 z hz), hsQ hz]
  exact unitMetric_div_unitCoefficient (he0 z hz) (hunit z hz)

/-- Generic complex-analysis bridge. Its only equation assumption is the
given weighted first-order equation; harmonicity is a conclusion. -/
theorem localEuclideanLaplacian_div_eq_zero_of_unitMetric
    {U : Set ℂ} (hU : IsOpen U) {s e Q H : ℂ → ℂ}
    (hs : ContDiffOn ℝ 2 s U) (he : AnalyticOnNhd ℂ e U)
    (he0 : ∀ z ∈ U, e z ≠ 0) (hQ : AnalyticOnNhd ℂ Q U)
    (hunit : ∀ z ∈ U, H z * star (e z) * e z = 1)
    (hsQ : EqOn (localDbar s) (fun z => star (Q z) / H z) U)
    {z : ℂ} (hz : z ∈ U) :
    localEuclideanLaplacian (fun w => s w / e w) z = 0 := by
  have hsdiv : ContDiffOn ℝ 2 (fun w => s w / e w) U := by
    intro w hw
    have hei : AnalyticAt ℂ (fun v => (e v)⁻¹) w := (he w hw).inv (he0 w hw)
    have hei_smooth : ContDiffAt ℝ 2 (fun v => (e v)⁻¹) w :=
      (hei.restrictScalars (𝕜 := ℝ)).contDiffAt
    simpa only [div_eq_mul_inv] using
      ((hs.contDiffAt (hU.mem_nhds hw)).mul hei_smooth).contDiffWithinAt
  exact localEuclideanLaplacian_eq_zero_of_localDbar_eqOn_star_analytic
    hU hsdiv (hQ.mul he)
    (localDbar_div_eqOn_star_mul_of_unitMetric hU hs he he0 hunit hsQ) hz

end ArithCoh.Archimedean
