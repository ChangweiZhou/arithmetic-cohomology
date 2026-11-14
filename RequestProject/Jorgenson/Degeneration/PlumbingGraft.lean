module

public import RequestProject.Jorgenson.Degeneration.PlumbingFamily
public import RequestProject.Jorgenson.ForwardJorgensonCollar
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth positive metric graft in plumbing log-polar coordinates

The outer cutoff changes from zero to one between radii 1/4 and 1/2.
The two cutoff supports are disjoint for the allowed plumbing parameters.
The central band has exactly the collar metric; each outer end has exactly
the corresponding fixed base metric coefficient. These local coefficients
are ingredients for the global grafted metric, not an assumed global metric.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

def Parameter.logLength (τ : Parameter) : ℝ := -Real.log ‖τ.value‖

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem Parameter.logLength_large (τ : Parameter) : 4 * Real.log 2 < τ.logLength := by
  have h := Real.log_lt_log (norm_pos_iff.mpr τ.nonzero) τ.small
  have hlog : Real.log (1 / 16 : ℝ) = -4 * Real.log 2 := by
    rw [show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rw [hlog] at h
  dsimp [Parameter.logLength]
  linarith

theorem Parameter.logLength_pos (τ : Parameter) : 0 < τ.logLength := by
  linarith [τ.logLength_large, log_two_pos]

/-- Fixed cutoff supported outside the disk of radius 1/4 and equal to one
outside the disk of radius 1/2, expressed in log radius. -/
def endCutoff (s : ℝ) : ℝ := Real.smoothTransition ((s + 2 * Real.log 2) / Real.log 2)

theorem endCutoff_nonneg (s : ℝ) : 0 ≤ endCutoff s := Real.smoothTransition.nonneg _
theorem endCutoff_le_one (s : ℝ) : endCutoff s ≤ 1 := Real.smoothTransition.le_one _

theorem endCutoff_zero {s : ℝ} (hs : s ≤ -2 * Real.log 2) : endCutoff s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) log_two_pos.le

theorem endCutoff_one {s : ℝ} (hs : -Real.log 2 ≤ s) : endCutoff s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ log_two_pos).mpr
  linarith

theorem endCutoff_smooth : ContDiff ℝ ∞ endCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const (Real.log 2))

/-- The two fixed transition annuli never overlap. -/
theorem endCutoff_disjoint (τ : Parameter) (s : ℝ) :
    endCutoff s = 0 ∨ endCutoff (-τ.logLength - s) = 0 := by
  by_cases hs : s ≤ -2 * Real.log 2
  · exact Or.inl (endCutoff_zero hs)
  · exact Or.inr (endCutoff_zero (by linarith [τ.logLength_large]))

theorem central_weight_nonneg (τ : Parameter) (s : ℝ) :
    0 ≤ 1 - endCutoff s - endCutoff (-τ.logLength - s) := by
  rcases endCutoff_disjoint τ s with h | h <;> rw [h] <;>
    linarith [endCutoff_le_one s, endCutoff_le_one (-τ.logLength - s)]

/-- Model coefficient in ds²+dθ². -/
def modelDensity (τ : Parameter) (s : ℝ) : ℝ :=
  Collar.lam (Real.pi / τ.logLength) s ^ 2

theorem modelDensity_pos (τ : Parameter) {s : ℝ} (hs : s ∈ Ioo (-τ.logLength) 0) :
    0 < modelDensity τ s := by
  apply sq_pos_of_pos
  apply Collar.lam_pos (div_pos Real.pi_pos τ.logLength_pos) hs.2
  have h : -Real.pi / (Real.pi / τ.logLength) = -τ.logLength := by field_simp
  rw [h]
  exact hs.1

/-- Exact reflection invariance of the model under the plumbing transition. -/
theorem modelDensity_reflect (τ : Parameter) (s : ℝ) :
    modelDensity τ (-τ.logLength - s) = modelDensity τ s := by
  have h : -(Real.pi / τ.logLength) * (-τ.logLength - s) =
      Real.pi - (-(Real.pi / τ.logLength) * s) := by
    field_simp [τ.logLength_pos.ne']
    ring
  unfold modelDensity Collar.lam
  rw [h, Real.sin_pi_sub]

/-- Log-polar metric coefficient grafted from the two fixed branch metrics.
The angular reflection records arg(z₂)=arg(τ)-arg(z₁). -/
def graftDensity (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) (s θ : ℝ) : ℝ :=
  (1 - endCutoff s - endCutoff (-τ.logLength - s)) * modelDensity τ s +
    endCutoff s * F₁ s θ +
      endCutoff (-τ.logLength - s) * F₂ (-τ.logLength - s) (arg - θ)

theorem convex_pair_pos {c F G : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hF : 0 < F) (hG : 0 < G) : 0 < (1 - c) * F + c * G := by
  by_cases h : c = 1
  · simp [h, hG]
  · have hw : 0 < 1 - c := by rcases lt_or_eq_of_le hc1 with hl | he; linarith; exact False.elim (h he)
    exact add_pos_of_pos_of_nonneg (mul_pos hw hF) (mul_nonneg hc hG.le)

theorem graftDensity_pos (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    {s θ : ℝ} (hs : s ∈ Ioo (-τ.logLength) 0)
    (hF₁ : 0 < F₁ s θ) (hF₂ : 0 < F₂ (-τ.logLength - s) (arg - θ)) :
    0 < graftDensity τ arg F₁ F₂ s θ := by
  have hm := modelDensity_pos τ hs
  rcases endCutoff_disjoint τ s with h | h
  · simp only [graftDensity, h, sub_zero, zero_mul, add_zero]
    exact convex_pair_pos (endCutoff_nonneg _) (endCutoff_le_one _) hm hF₂
  · simp only [graftDensity, h, sub_zero, zero_mul, add_zero]
    exact convex_pair_pos (endCutoff_nonneg _) (endCutoff_le_one _) hm hF₁

/-- Exact model agreement on an open band about the core. -/
theorem graftDensity_central (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    {s θ : ℝ} (hs : s ≤ -2 * Real.log 2) (hs' : -τ.logLength - s ≤ -2 * Real.log 2) :
    graftDensity τ arg F₁ F₂ s θ = modelDensity τ s := by
  simp [graftDensity, endCutoff_zero hs, endCutoff_zero hs']

theorem graftDensity_outer (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    {s θ : ℝ} (hs : -Real.log 2 ≤ s) : graftDensity τ arg F₁ F₂ s θ = F₁ s θ := by
  have h := endCutoff_one hs
  have hi : endCutoff (-τ.logLength - s) = 0 := by
    rcases endCutoff_disjoint τ s with hh | hh
    · rw [h] at hh; norm_num at hh
    · exact hh
  simp [graftDensity, h, hi]

theorem graftDensity_reflect (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) (s θ : ℝ) :
    graftDensity τ arg F₂ F₁ (-τ.logLength - s) (arg - θ) =
      graftDensity τ arg F₁ F₂ s θ := by
  simp only [graftDensity, modelDensity_reflect,
    show -τ.logLength - (-τ.logLength - s) = s by ring,
    show arg - (arg - θ) = θ by ring]
  ring

/-- At the core the graft has exactly the collar density, independently of
the background metrics. This does not yet assert a global geodesic theorem. -/
theorem graftDensity_core (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ) (θ : ℝ) :
    graftDensity τ arg F₁ F₂ (-τ.logLength / 2) θ = (Real.pi / τ.logLength) ^ 2 := by
  rw [graftDensity_central τ arg F₁ F₂ (by linarith [τ.logLength_large])
    (by linarith [τ.logLength_large])]
  exact congrArg (fun x : ℝ => x ^ 2) (Collar.core_lam τ.logLength_pos)

/-- Smoothness of the exact hyperbolic coefficient throughout the open neck. -/
theorem modelDensity_smooth (τ : Parameter) :
    ContDiffOn ℝ ∞ (modelDensity τ) (Ioo (-τ.logLength) 0) := by
  have ha : 0 < Real.pi / τ.logLength := div_pos Real.pi_pos τ.logLength_pos
  have hsin : ContDiffOn ℝ ∞ (fun s : ℝ => Real.sin (-(Real.pi / τ.logLength) * s))
      (Ioo (-τ.logLength) 0) :=
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffOn
  unfold modelDensity Collar.lam
  apply (contDiffOn_const.div hsin ?_).pow 2
  intro s hs
  have hbound : -Real.pi / (Real.pi / τ.logLength) < s := by
    have h : -Real.pi / (Real.pi / τ.logLength) = -τ.logLength := by field_simp
    rw [h]
    exact hs.1
  have hp := Collar.lam_pos ha hs.2 hbound
  exact ((div_pos_iff_of_pos_left ha).mp hp).ne'

/-- The domain of the log-polar covering of the neck. -/
def logStrip (τ : Parameter) : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-τ.logLength) 0}

/-- Smoothness of the graft from smooth fixed branch metric coefficients. -/
theorem graftDensity_smooth (τ : Parameter) (arg : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (hF₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F₁ p.1 p.2) (logStrip τ))
    (hF₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => F₂ p.1 p.2) (logStrip τ)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => graftDensity τ arg F₁ F₂ p.1 p.2) (logStrip τ) := by
  have hc₁ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => endCutoff p.1) :=
    endCutoff_smooth.comp contDiff_fst
  have hc₂ : ContDiff ℝ ∞ (fun p : ℝ × ℝ => endCutoff (-τ.logLength - p.1)) :=
    endCutoff_smooth.comp (contDiff_const.sub contDiff_fst)
  have hR : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (-τ.logLength - p.1, arg - p.2)) :=
    (contDiff_const.sub contDiff_fst).prodMk (contDiff_const.sub contDiff_snd)
  have hmaps : MapsTo (fun p : ℝ × ℝ => (-τ.logLength - p.1, arg - p.2))
      (logStrip τ) (logStrip τ) := by
    intro p hp
    change -τ.logLength < -τ.logLength - p.1 ∧ -τ.logLength - p.1 < 0
    exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hF₂' := hF₂.comp hR.contDiffOn hmaps
  have hm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => modelDensity τ p.1) (logStrip τ) :=
    (modelDensity_smooth τ).comp contDiff_fst.contDiffOn (fun p hp => hp)
  exact ((((contDiffOn_const.sub hc₁.contDiffOn).sub hc₂.contDiffOn).mul hm).add
    (hc₁.contDiffOn.mul hF₁)).add (hc₂.contDiffOn.mul hF₂')

/-- The central band is open and contains the core. -/
def centralBand (τ : Parameter) : Set ℝ := Ioo (-τ.logLength + 2 * Real.log 2) (-2 * Real.log 2)

theorem core_mem_centralBand (τ : Parameter) : -τ.logLength / 2 ∈ centralBand τ := by
  constructor <;> linarith [τ.logLength_large]

theorem centralBand_subset_strip (τ : Parameter) : centralBand τ ⊆ Ioo (-τ.logLength) 0 := by
  intro s hs
  exact ⟨by linarith [hs.1, log_two_pos], by linarith [hs.2, log_two_pos]⟩

theorem graftDensity_on_centralBand (τ : Parameter) (arg : ℝ)
    (F₁ F₂ : ℝ → ℝ → ℝ) (θ : ℝ) :
    EqOn (fun s => graftDensity τ arg F₁ F₂ s θ) (modelDensity τ) (centralBand τ) := by
  intro s hs
  exact graftDensity_central τ arg F₁ F₂ hs.2.le (by linarith [hs.1])

end ArithCoh.Jorgenson.Degeneration.Plumbing
