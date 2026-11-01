module

public import RequestProject.Jorgenson.Degeneration.PlumbingCuspLimit
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Joint smoothness of the actual collar model through pinching scale zero -/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

/-- The regularized complex sine quotient restricts to the genuine real sinc. -/
theorem complexSineSlope_real (x : ℝ) :
    (dslope Complex.sin 0 (x : ℂ)).re = Real.sinc x := by
  by_cases hx : x = 0
  · subst x
    simp [Complex.deriv_sin]
  · rw [dslope_of_ne _ (by exact_mod_cast hx), slope_def_field]
    simp only [Complex.sin_zero, sub_zero, ← Complex.ofReal_sin, ← Complex.ofReal_div,
      Complex.ofReal_re, Real.sinc_of_ne_zero hx]

/-- Smoothness follows from the actual removable holomorphic singularity, not an assumed expansion. -/
theorem sinc_contDiff : ContDiff ℝ ∞ Real.sinc := by
  have hd : Differentiable ℂ (dslope Complex.sin 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
      Complex.differentiable_sin.differentiableOn)
  have hs : ContDiff ℝ ∞ (fun x : ℝ => (dslope Complex.sin 0 (x : ℂ)).re) :=
    hd.contDiff.real_of_complex
  simpa only [complexSineSlope_real] using hs

/-- The genuine collar coefficient has a smooth joint extension near every fixed cusp point. -/
theorem regularCollarLam_joint_contDiffAt {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => regularCollarLam p.1 p.2) (0, s) := by
  unfold regularCollarLam
  apply contDiffAt_const.div
    (contDiffAt_snd.neg.mul (sinc_contDiff.contDiffAt.comp _
      (contDiffAt_fst.neg.mul contDiffAt_snd)))
  simpa using neg_ne_zero.mpr hs

/-- Squaring preserves the smooth extension of the actual metric density. -/
theorem regularCollarDensity_joint_contDiffAt {s : ℝ} (hs : s ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => regularCollarLam p.1 p.2 ^ 2) (0, s) :=
  (regularCollarLam_joint_contDiffAt hs).pow 2

end ArithCoh.Jorgenson.Degeneration.Plumbing
