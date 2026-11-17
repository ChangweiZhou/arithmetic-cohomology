import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The local removable-singularity statement behind `log ‖1_D‖_h + Σ n_q g_A(·, q)`

Near a point `c` of `D_σ`, in a holomorphic frame chart, the canonical section
of `O(D)` has a coefficient `f` that is holomorphic with a zero of order
`n = n_c` at `c`, and `g_A(·, c) = −log |z − c| + (smooth)`. The logarithmic
singularities cancel because

  `log |f(z)| − n log |z − c| = log |u(z)|` near `c`, with `u` holomorphic and nonvanishing

(`log_norm_sub_order_eventually`), and `log |u|` is smooth
(`contDiffAt_log_norm_of_ne_zero`). Hence
`log ‖1_D‖_h + Σ_q n_q g_A(·, q) = log |f| + ½ log w − n log|z − c| + (smooth)`
is smooth at `c`: **`log_norm_add_order_smooth`**.

This is the local analytic core. Assembling it on `X_σ` needs the frame
coefficient of the actual canonical section `1_D` of `RR.divisorSheaf`
(analytic with order `n_c`) and the local form of the branch's
`complexFibreNormalizedLogPotential` in the same chart; both are recorded in
docs/ZHANG/REUSE_AUDIT.md.
-/

set_option autoImplicit false
noncomputable section
open scoped Topology ContDiff
open Filter

namespace ArithCoh.Zhang

/-- `log |u|` is smooth (over `ℝ`) at a point where the holomorphic `u` does not vanish. -/
theorem contDiffAt_log_norm_of_ne_zero {u : ℂ → ℂ} {c : ℂ} (hu : AnalyticAt ℂ u c)
    (hu0 : u c ≠ 0) : ContDiffAt ℝ ∞ (fun z => Real.log ‖u z‖) c := by
  have hus : ContDiffAt ℝ ∞ u c := (hu.contDiffAt (n := ∞)).restrict_scalars ℝ
  have hsq : ContDiffAt ℝ ∞ (fun z => Complex.normSq (u z)) c := by
    have : (fun z => Complex.normSq (u z)) = fun z => (u z).re * (u z).re + (u z).im * (u z).im := by
      funext z; rfl
    rw [this]
    have hre := (Complex.reCLM.contDiff.contDiffAt).comp c hus
    have him := (Complex.imCLM.contDiff.contDiffAt).comp c hus
    exact (hre.mul hre).add (him.mul him)
  have hlog := hsq.log (Complex.normSq_pos.mpr hu0).ne'
  have heq : (fun z => Real.log ‖u z‖) = fun z => (1 / 2 : ℝ) * Real.log (Complex.normSq (u z)) := by
    funext z
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  rw [heq]
  exact contDiffAt_const.mul hlog

/-- **Cancellation of the logarithmic singularity.** If `f` is analytic at `c`
with a zero of order `n`, then near `c` (off `c`)
`log |f z| − n log |z − c| = log |u z|` for an analytic nonvanishing `u`. -/
theorem log_norm_sub_order_eventually {f : ℂ → ℂ} {c : ℂ} {n : ℕ} (hf : AnalyticAt ℂ f c)
    (hord : analyticOrderAt f c = n) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u c ∧ u c ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] c, Real.log ‖f z‖ - n * Real.log ‖z - c‖ = Real.log ‖u z‖ := by
  obtain ⟨u, hu, hu0, hfu⟩ := hf.analyticOrderAt_eq_natCast.mp hord
  refine ⟨u, hu, hu0, ?_⟩
  have hune : ∀ᶠ z in 𝓝 c, u z ≠ 0 := hu.continuousAt.eventually_ne hu0
  filter_upwards [nhdsWithin_le_nhds hfu, nhdsWithin_le_nhds hune, self_mem_nhdsWithin]
    with z hz hzu hzc
  have hzc' : z - c ≠ 0 := sub_ne_zero.mpr hzc
  rw [hz, smul_eq_mul, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hzc'))
    (norm_ne_zero_iff.mpr hzu), Real.log_pow]
  ring

/-- **Removable singularity, local form.** Let `f` be analytic at `c` with a
zero of order `n`, `w > 0` smooth near `c` (the metric weight of the frame),
and `R` smooth near `c` (the regular part of the Green function). Then the
function `log |f| + ½ log w − n log |z − c| + R`, defined off `c`, agrees near
`c` with a function that is smooth at `c`. -/
theorem log_norm_add_order_smooth {f : ℂ → ℂ} {c : ℂ} {n : ℕ} (hf : AnalyticAt ℂ f c)
    (hord : analyticOrderAt f c = n) {w R : ℂ → ℝ} (hw : ContDiffAt ℝ ∞ w c) (hw0 : 0 < w c)
    (hR : ContDiffAt ℝ ∞ R c) :
    ∃ F : ℂ → ℝ, ContDiffAt ℝ ∞ F c ∧
      ∀ᶠ z in 𝓝[≠] c, Real.log ‖f z‖ + (1 / 2 : ℝ) * Real.log (w z) -
        n * Real.log ‖z - c‖ + R z = F z := by
  obtain ⟨u, hu, hu0, hev⟩ := log_norm_sub_order_eventually hf hord
  refine ⟨fun z => Real.log ‖u z‖ + (1 / 2 : ℝ) * Real.log (w z) + R z,
    ((contDiffAt_log_norm_of_ne_zero hu hu0).add (contDiffAt_const.mul (hw.log hw0.ne'))).add hR,
    ?_⟩
  filter_upwards [hev] with z hz
  linarith

end ArithCoh.Zhang
