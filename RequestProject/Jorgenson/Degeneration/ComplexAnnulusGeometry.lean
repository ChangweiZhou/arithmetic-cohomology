module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Actual annular neighborhoods and boundary contours

These geometric and contour facts support decomposition of an arbitrary
holomorphic neck coefficient. They concern the actual complex annulus and do
not assume a Laurent expansion or a sewing representation.
-/

@[expose] public noncomputable section

open Set Topology Complex

namespace ArithCoh.Jorgenson.Degeneration.ComplexAnnulus

def closedAnnulus (r R : ℝ) : Set ℂ := Metric.closedBall 0 R \ Metric.ball 0 r

def openAnnulus (r R : ℝ) : Set ℂ := Metric.ball 0 R \ Metric.closedBall 0 r

theorem mem_closedAnnulus {r R : ℝ} {z : ℂ} :
    z ∈ closedAnnulus r R ↔ r ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  simp only [closedAnnulus, mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    not_lt, and_comm]

theorem mem_openAnnulus {r R : ℝ} {z : ℂ} :
    z ∈ openAnnulus r R ↔ r < ‖z‖ ∧ ‖z‖ < R := by
  simp only [openAnnulus, mem_diff, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right,
    not_le, and_comm]

theorem openAnnulus_isOpen (r R : ℝ) : IsOpen (openAnnulus r R) :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

theorem open_subset_closed (r R : ℝ) : openAnnulus r R ⊆ closedAnnulus r R := by
  intro z hz
  exact mem_closedAnnulus.mpr ⟨(mem_openAnnulus.mp hz).1.le, (mem_openAnnulus.mp hz).2.le⟩

theorem closedAnnulus_mem_nhds {r R : ℝ} {z : ℂ} (hz : r < ‖z‖ ∧ ‖z‖ < R) :
    closedAnnulus r R ∈ 𝓝 z :=
  Filter.mem_of_superset ((openAnnulus_isOpen r R).mem_nhds (mem_openAnnulus.mpr hz))
    (open_subset_closed r R)

theorem sphere_subset_closedAnnulus {r ρ R : ℝ} (hlo : r ≤ ρ) (hhi : ρ ≤ R) :
    Metric.sphere (0 : ℂ) ρ ⊆ closedAnnulus r R := by
  intro z hz
  have hn : ‖z‖ = ρ := by simpa only [Metric.mem_sphere, dist_zero_right] using hz
  exact mem_closedAnnulus.mpr ⟨by rwa [hn], by rwa [hn]⟩

theorem ne_of_inner_sphere {r : ℝ} {z ζ : ℂ} (hz : r < ‖z‖)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) r) : ζ ≠ z := by
  intro he
  subst ζ
  have hn : ‖z‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
  linarith

theorem ne_of_outer_sphere {R : ℝ} {z ζ : ℂ} (hz : ‖z‖ < R)
    (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) : ζ ≠ z := by
  intro he
  subst ζ
  have hn : ‖z‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hζ
  linarith

theorem reciprocal_integral_zero {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : r < ‖z‖) :
    (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
  have hd : DifferentiableOn ℂ (fun ζ : ℂ => (ζ - z)⁻¹) (Metric.closedBall 0 r) := by
    apply (differentiableOn_id.sub (differentiableOn_const z)).inv
    intro ζ hζ
    apply sub_ne_zero.mpr
    intro he
    change ζ = z at he
    subst ζ
    have hn : ‖z‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hζ
    exact (not_le_of_gt hz) hn
  exact (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr

end ArithCoh.Jorgenson.Degeneration.ComplexAnnulus
