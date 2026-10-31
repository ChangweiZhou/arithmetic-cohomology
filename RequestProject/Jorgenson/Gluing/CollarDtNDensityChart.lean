module

public import RequestProject.Jorgenson.Gluing.CollarDtNDensityCyl
public import RequestProject.Jorgenson.Gluing.CollarDtNFlatLink
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The chart function of a smooth finite synthesis (gluing route, B6 density)

For a shift `c`, a finite set `s` and smooth profiles `ψₙ` vanishing off `(δ, L − δ)`,
`annTest c s ψ : ℂ → ℂ` is

  `z ↦ Σₙ∈s |z|^{-1/2} (z/|z|)ⁿ ψₙ(log |z| − c)`,

the neck-chart function whose half-twisted cylinder frame at `log |z| = t + c` is the finite
synthesis `Σₙ∈s e^{i(n+½)θ} ψₙ(t)` (`cylFrame_annTest`). It is smooth on all of `ℂ`
(`contDiff_annTest`) and vanishes off the open annulus `e^{c+δ} < |z| < e^{c+L−δ}`
(`annTest_eq_zero`), hence has compact support in it.

Also `ΦVa_eq_of_eqOn`: `ΦVa` only depends on the triple on `[0, L] × ℝ`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology
open Set Filter MeasureTheory intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.NeckTrace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### `ΦVa` depends only on `[0, L] × ℝ` -/

section Congr

variable {τ L : ℝ}

theorem cylMode_eq_zero_of {G : ℝ → ℝ → ℂ} {t : ℝ} (hG : ∀ θ, G t θ = 0) (n : ℤ) :
    cylMode τ G n t = 0 := by
  rw [cylMode, show (fun θ => untwist τ θ * G t θ) = fun _ => (0 : ℂ) from
    funext fun θ => by rw [hG θ, mul_zero], fourierCoeffOn_zero_fun]

/-- **`ΦVa` only sees the triple on `[0, L] × ℝ`.** -/
theorem ΦVa_eq_of_eqOn (hL : 0 ≤ L) (p q : cylSub τ L)
    (h : ∀ t ∈ Icc 0 L, ∀ θ, p.1.1 t θ = q.1.1 t θ ∧ p.1.2.1 t θ = q.1.2.1 t θ ∧
      p.1.2.2 t θ = q.1.2.2 t θ) :
    ΦVa τ L p = ΦVa τ L q := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  have hsq := normSq_ΦVa hL (p - q)
  have hE : cylEnergy 1 L (p - q).1.1 (p - q).1.2.1 (p - q).1.2.2 = 0 := by
    unfold cylEnergy
    rw [integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
    · simp
    rw [uIcc_of_le hL] at ht
    simp only
    rw [integral_congr (g := fun _ => (0 : ℝ)) fun θ _ => ?_]
    · simp
    obtain ⟨h1, h2, h3⟩ := h t ht θ
    change 1 / 4 * ‖(p.1.2.1 t θ - q.1.2.1 t θ) + Complex.I * (p.1.2.2 t θ - q.1.2.2 t θ)‖ ^ 2 +
      1 * ‖p.1.1 t θ - q.1.1 t θ‖ ^ 2 = 0
    rw [h1, h2, h3]; simp
  have hγ : γD τ L (p - q) = 0 := by
    refine twoCircle_ext ?_ ?_
    · rw [γD_fst]; ext n
      change traceSeq τ (p.1.1 - q.1.1) 0 n = 0
      rw [traceSeq, cylMode_eq_zero_of (fun θ => by
        rw [Pi.sub_apply, Pi.sub_apply, (h 0 ⟨le_rfl, hL⟩ θ).1, sub_self]), mul_zero]
    · rw [γD_snd]; ext n
      change traceSeq τ (p.1.1 - q.1.1) L n = 0
      rw [traceSeq, cylMode_eq_zero_of (fun θ => by
        rw [Pi.sub_apply, Pi.sub_apply, (h L ⟨hL, le_rfl⟩ θ).1, sub_self]), mul_zero]
  rw [hE, hγ, norm_zero] at hsq
  have : ‖ΦVa τ L (p - q)‖ ^ 2 = 0 := by rw [hsq]; ring
  exact pow_eq_zero_iff two_ne_zero |>.mp this

end Congr

/-! ### The chart function -/

/-- **The neck-chart function of a finite synthesis**:
`z ↦ Σₙ∈s e^{-(log|z|)/2} (z/|z|)ⁿ ψₙ(log |z| − c)`. -/
def annTest (c : ℝ) (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑ n ∈ s, (Real.exp (-(Real.log ‖z‖) / 2) : ℂ) * (z / (‖z‖ : ℂ)) ^ n * ψ n (Real.log ‖z‖ - c)

theorem cyl_div_norm (u θ : ℝ) : cyl u θ / (‖cyl u θ‖ : ℂ) = Complex.exp (θ * Complex.I) := by
  rw [norm_cyl, cyl]
  have : (Real.exp u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'
  field_simp

/-- **The half-twisted frame of `annTest` is the finite synthesis.** -/
theorem cylFrame_annTest (c : ℝ) (s : Finset ℤ) (ψ : ℤ → ℝ → ℂ) (t θ : ℝ) :
    cylFrame (1 / 2) (annTest c s ψ) (t + c) θ = ∑ n ∈ s, twChar (1 / 2) n θ * ψ n t := by
  rw [cylFrame, annTest, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [cyl_div_norm, norm_cyl, Real.log_exp, add_sub_cancel_right, ← Complex.exp_int_mul,
    Complex.ofReal_exp, twChar]
  have e : ∀ A B C : ℂ, Complex.exp A * (Complex.exp B * Complex.exp C * ψ n t) =
      Complex.exp (A + B + C) * ψ n t := fun A B C => by
    rw [Complex.exp_add, Complex.exp_add]; ring
  rw [e]
  congr 2
  push_cast
  ring

section Support

variable {c L δ : ℝ} {s : Finset ℤ} {ψ : ℤ → ℝ → ℂ}

theorem annTest_eq_zero (hcL : L + c ≤ 0) (hδ : 0 ≤ δ) (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) {z : ℂ}
    (hz : ¬ (Real.exp (c + δ) < ‖z‖ ∧ ‖z‖ < Real.exp (c + (L - δ)))) : annTest c s ψ z = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [hψ n _ fun h => hz ?_, mul_zero]
  by_cases h0 : z = 0
  · subst h0
    simp only [norm_zero, Real.log_zero, zero_sub] at h
    exact absurd h.2 (by linarith)
  · have hp : 0 < ‖z‖ := norm_pos_iff.mpr h0
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_log hp]; exact Real.exp_lt_exp.mpr (by linarith [h.1])
    · rw [← Real.exp_log hp]; exact Real.exp_lt_exp.mpr (by linarith [h.2])

theorem contDiff_annTest (hcL : L + c ≤ 0) (hδ : 0 < δ) (hψs : ∀ n, ContDiff ℝ ∞ (ψ n))
    (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) : ContDiff ℝ ∞ (annTest c s ψ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have hb : Metric.ball (0 : ℂ) (Real.exp (c + δ)) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds _ (Real.exp_pos _)
    filter_upwards [hb] with w hw
    refine annTest_eq_zero hcL hδ.le hψ fun h => ?_
    rw [Metric.mem_ball, dist_zero_right] at hw
    linarith [h.1]
  · have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
    have hnp : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.contDiffAt_log.mpr hnp.ne').comp z hn
    refine ContDiffAt.sum fun n _ => ?_
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (Real.exp (-(Real.log ‖w‖) / 2) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z
        (Real.contDiff_exp.contDiffAt.comp z (hlog.neg.div_const 2))
    have hq : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
      contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp z hn).inv
        (Complex.ofReal_ne_zero.mpr hnp.ne'))
    have hq0 : z / (‖z‖ : ℂ) ≠ 0 :=
      div_ne_zero hz (Complex.ofReal_ne_zero.mpr hnp.ne')
    have hpow : ContDiffAt ℝ ∞ (fun u : ℂ => u ^ n) (z / (‖z‖ : ℂ)) :=
      ((analyticAt_id (𝕜 := ℂ)).zpow hq0).contDiffAt.restrict_scalars ℝ
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => (w / (‖w‖ : ℂ)) ^ n) z :=
      ContDiffAt.comp (g := fun u : ℂ => u ^ n) z hpow hq
    have h3 : ContDiffAt ℝ ∞ (fun w : ℂ => ψ n (Real.log ‖w‖ - c)) z :=
      (hψs n).contDiffAt.comp z (hlog.sub contDiffAt_const)
    exact (h1.mul h2).mul h3

/-- The closed annulus carrying the support. -/
def annTestK (c L δ : ℝ) : Set ℂ :=
  {z | Real.exp (c + δ) ≤ ‖z‖} ∩ {z | ‖z‖ ≤ Real.exp (c + (L - δ))}

theorem isCompact_annTestK (c L δ : ℝ) : IsCompact (annTestK c L δ) := by
  refine (isCompact_closedBall (0 : ℂ) (Real.exp (c + (L - δ)))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]; exact hz.2

theorem tsupport_annTest_subset (hcL : L + c ≤ 0) (hδ : 0 ≤ δ) (hψ : ∀ n, ∀ t, t ∉ Ioo δ (L - δ) → ψ n t = 0) :
    tsupport (annTest c s ψ) ⊆ annTestK c L δ := by
  refine closure_minimal (fun z hz => ?_) ((isCompact_annTestK c L δ).isClosed)
  by_contra h
  exact hz (annTest_eq_zero hcL hδ hψ fun h' => h ⟨h'.1.le, h'.2.le⟩)

end Support

end ArithCoh.Jorgenson.Gluing.CollarDtN
