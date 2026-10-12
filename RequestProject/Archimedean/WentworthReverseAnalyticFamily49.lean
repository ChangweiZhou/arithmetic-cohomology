module

public import RequestProject.Archimedean.WentworthReversePlumbingTransition49
public import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false

/-!
# Wentworth Lemma 4.9: compact-polydisk analytic coefficients

The previous collar theorem assumed bounds H,F,G on the functions
h(t), f(t,z+t/z), g(t,z+t/z). Here those uniform bounds are obtained
from continuity on ONE FIXED COMPACT POLYDISK, for an entire finite
A-period-normalized basis at the same time.

A local holomorphic family restricts to a continuous family on a
sufficiently small compact polydisk. Proving that the genuine plumbing
differentials produce these analytic functions remains a separate
geometric input (W08 proof of Lemma 4.9, equations (4.15)-(4.18)).
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthReverse

/-- The fixed compact parameter disk of radius R². -/
def plumbingParameterDisk (R : ℝ) : Set ℂ :=
  Metric.closedBall 0 (R ^ 2)

/-- The fixed compact disk of analytic x arguments, radius 2R. -/
def plumbingArgumentDisk (R : ℝ) : Set ℂ :=
  Metric.closedBall 0 (2 * R)

/-- The ONE fixed compact polydisk containing every (t,z+t/z)
on the retained collar 0 < |z| <= R, |t| <= |z|². -/
def plumbingAnalyticPolydisk (R : ℝ) : Set (ℂ × ℂ) :=
  plumbingParameterDisk R ×ˢ plumbingArgumentDisk R

theorem plumbingAnalyticPolydisk_isCompact (R : ℝ) :
    IsCompact (plumbingAnalyticPolydisk R) := by
  unfold plumbingAnalyticPolydisk plumbingParameterDisk plumbingArgumentDisk
  exact (isCompact_closedBall (0 : ℂ) (R ^ 2)).prod
    (isCompact_closedBall (0 : ℂ) (2 * R))

/-- Continuity of a finite vector of analytic coefficient functions
on one compact polydisk gives a COMMON scalar bound for every basis
index and for all three coefficient families simultaneously.

There is no supplied operator-norm or whole-density majorant. -/
theorem plumbing_analytic_coefficients_common_bound
    (n : ℕ) (R : ℝ)
    (f g : ℂ × ℂ → Fin n → ℂ) (h : ℂ → Fin n → ℂ)
    (hf : ContinuousOn f (plumbingAnalyticPolydisk R))
    (hg : ContinuousOn g (plumbingAnalyticPolydisk R))
    (hh : ContinuousOn h (plumbingParameterDisk R)) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (t w : ℂ), ‖t‖ ≤ R ^ 2 → ‖w‖ ≤ 2 * R →
      ∀ i : Fin n,
        ‖f (t, w) i‖ ≤ B ∧
        ‖g (t, w) i‖ ≤ B ∧
        ‖h t i‖ ≤ B := by
  have hC := plumbingAnalyticPolydisk_isCompact R
  obtain ⟨Bf, hF⟩ := hC.exists_bound_of_continuousOn hf
  obtain ⟨Bg, hG⟩ := hC.exists_bound_of_continuousOn hg
  have hT : IsCompact (plumbingParameterDisk R) := by
    unfold plumbingParameterDisk
    exact isCompact_closedBall _ _
  obtain ⟨Bh, hH⟩ := hT.exists_bound_of_continuousOn hh
  let B : ℝ := max 0 (max Bf (max Bg Bh))
  have hBf : Bf ≤ B :=
    (le_max_left Bf (max Bg Bh)).trans
      (le_max_right 0 (max Bf (max Bg Bh)))
  have hBg : Bg ≤ B :=
    (le_max_left Bg Bh).trans
      ((le_max_right Bf (max Bg Bh)).trans
        (le_max_right 0 (max Bf (max Bg Bh))))
  have hBh : Bh ≤ B :=
    (le_max_right Bg Bh).trans
      ((le_max_right Bf (max Bg Bh)).trans
        (le_max_right 0 (max Bf (max Bg Bh))))
  refine ⟨B, le_max_left 0 _, ?_⟩
  intro t w ht hw i
  have htMem : t ∈ plumbingParameterDisk R := by
    simpa [plumbingParameterDisk, Metric.mem_closedBall, dist_zero_right] using ht
  have hwMem : w ∈ plumbingArgumentDisk R := by
    simpa [plumbingArgumentDisk, Metric.mem_closedBall, dist_zero_right] using hw
  have htw : (t, w) ∈ plumbingAnalyticPolydisk R := ⟨htMem, hwMem⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ((norm_le_pi_norm (f (t, w)) i).trans (hF (t, w) htw)).trans hBf
  · exact ((norm_le_pi_norm (g (t, w)) i).trans (hG (t, w) htw)).trans hBg
  · exact ((norm_le_pi_norm (h t) i).trans (hH t htMem)).trans hBh

/-- Actual uniform O(1) for BOTH Wentworth coefficients W_t^+
and W_t^- at all surviving collar points and all finitely many
normalized holomorphic differentials. The dependence on |t| is removed,
not assumed away. -/
theorem plumbing_analytic_coefficients_collar_uniform
    (n : ℕ) (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1)
    (f g : ℂ × ℂ → Fin n → ℂ) (h : ℂ → Fin n → ℂ)
    (hf : ContinuousOn f (plumbingAnalyticPolydisk R))
    (hg : ContinuousOn g (plumbingAnalyticPolydisk R))
    (hh : ContinuousOn h (plumbingParameterDisk R)) :
    ∃ U : ℝ, 0 ≤ U ∧
      ∀ (t z : ℂ), 0 < ‖z‖ → ‖z‖ ≤ R → ‖t‖ ≤ ‖z‖ ^ 2 →
      ∀ i : Fin n,
        ‖wentworthCollarPlus t z (h t i)
          (f (t, z + t / z) i) (g (t, z + t / z) i)‖ ≤ U ∧
        ‖wentworthCollarMinus t z (h t i)
          (f (t, z + t / z) i) (g (t, z + t / z) i)‖ ≤ U := by
  obtain ⟨B, hB, hCommon⟩ :=
    plumbing_analytic_coefficients_common_bound n R f g h hf hg hh
  refine ⟨3 * B, mul_nonneg (by norm_num) hB, ?_⟩
  intro t z hz hzR htz i
  obtain ⟨htDisk, hwDisk⟩ :=
    collar49_analytic_argument_compact t z R hz hzR htz
  obtain ⟨hF, hG, hH⟩ :=
    hCommon t (z + t / z) htDisk hwDisk i
  have hz1 : ‖z‖ ≤ 1 := hzR.trans hR1
  constructor
  · have hb := collar49_plus_bound t z (h t i)
      (f (t, z + t / z) i) (g (t, z + t / z) i)
      B B B hz hz1 htz hH hF hG
    convert hb using 1 <;> ring
  · have hb := collar49_minus_bound t z (h t i)
      (f (t, z + t / z) i) (g (t, z + t / z) i)
      B B B hz hz1 htz hH hF hG
    convert hb using 1 <;> ring

end ArithCoh.Archimedean.WentworthReverse
end
