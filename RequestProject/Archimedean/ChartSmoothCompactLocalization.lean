module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Compactly supported localization of an actual smooth chart function

A function smooth on an open subset of the complex plane agrees near every
point with a globally smooth compactly supported function. The function is
constructed by multiplying the original function by a genuine `ContDiffBump`.
The bump's closed support lies in the given open set, so smoothness outside
that set follows from local equality to zero. No global smoothness or extension
of the original function is assumed.
-/

@[expose] public noncomputable section

open Set Metric Filter
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- Multiply a complex-valued chart function by an actual real smooth bump. -/
def chartSmoothCutoff {a : ℂ} (b : ContDiffBump a) (f : ℂ → ℂ) : ℂ → ℂ :=
  fun z => b z • f z

theorem chartSmoothCutoff_apply {a : ℂ} (b : ContDiffBump a)
    (f : ℂ → ℂ) (z : ℂ) : chartSmoothCutoff b f z = b z • f z := rfl

/-- Cutting off gives compact support even if the input is arbitrary away
from the bump's support. -/
theorem chartSmoothCutoff_hasCompactSupport {a : ℂ} (b : ContDiffBump a)
    (f : ℂ → ℂ) : HasCompactSupport (chartSmoothCutoff b f) :=
  b.hasCompactSupport.smul_right

theorem chartSmoothCutoff_tsupport_subset {a : ℂ} (b : ContDiffBump a)
    (f : ℂ → ℂ) : tsupport (chartSmoothCutoff b f) ⊆ tsupport b :=
  tsupport_smul_subset_left b f

/-- The cutoff agrees with the original function on the bump's inner ball. -/
theorem chartSmoothCutoff_eqOn_ball {a : ℂ} (b : ContDiffBump a)
    (f : ℂ → ℂ) : EqOn (chartSmoothCutoff b f) f (ball a b.rIn) := by
  intro z hz
  rw [chartSmoothCutoff_apply, b.one_of_mem_closedBall (ball_subset_closedBall hz),
    one_smul]

/-- Only local smoothness on the open set containing the bump's closed support
is needed for global smoothness of the product. -/
theorem chartSmoothCutoff_contDiff {U : Set ℂ} {a : ℂ} {n : ℕ∞}
    (hU : IsOpen U) (b : ContDiffBump a) (hb : tsupport b ⊆ U)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ n f U) :
    ContDiff ℝ n (chartSmoothCutoff b f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport b
  · exact b.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hb hz)))
  · have hzero : (b : ℂ → ℝ) =ᶠ[𝓝 z] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hz
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact hzero.mono fun w hw => by
      simp only [chartSmoothCutoff, Pi.zero_apply] at hw ⊢
      rw [hw, zero_smul]

/-- Construct a smooth compactly supported localization with its entire closed
support in the original open set. The inner ball is nonempty and lies in `U`. -/
theorem exists_smoothCompactSupport_tsupport_subset_eqOn_ball
    {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ g : ℂ → ℂ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧
        EqOn g f (ball a r) := by
  obtain ⟨R, hRpos, hR⟩ : ∃ R : ℝ, 0 < R ∧ closedBall a R ⊆ U :=
    nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  let b : ContDiffBump a :=
    { rIn := R / 2
      rOut := R
      rIn_pos := half_pos hRpos
      rIn_lt_rOut := half_lt_self hRpos }
  have hb : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact hR
  refine ⟨b.rIn, b.rIn_pos, ?_, chartSmoothCutoff b f,
    chartSmoothCutoff_contDiff hU b hb hf,
    chartSmoothCutoff_hasCompactSupport b f,
    (chartSmoothCutoff_tsupport_subset b f).trans hb,
    chartSmoothCutoff_eqOn_ball b f⟩
  exact (ball_subset_ball b.rIn_lt_rOut.le).trans (ball_subset_closedBall.trans hR)

/-- Every smooth local complex function has a genuine smooth compactly
supported representative on a smaller ball about the chosen point. -/
theorem exists_smoothCompactSupport_eqOn_ball
    {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ r > 0, ball a r ⊆ U ∧ ∃ g : ℂ → ℂ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ EqOn g f (ball a r) := by
  obtain ⟨r, hr, hrU, g, hg, hgc, _, heq⟩ :=
    exists_smoothCompactSupport_tsupport_subset_eqOn_ball hU ha hf
  exact ⟨r, hr, hrU, g, hg, hgc, heq⟩

end ArithCoh.Archimedean
