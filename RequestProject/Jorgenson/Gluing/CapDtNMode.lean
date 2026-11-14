module

public import RequestProject.Jorgenson.Gluing.CapLichnerowiczMode
public import RequestProject.Jorgenson.Gluing.CollarDtNMode
public import RequestProject.Jorgenson.Gluing.KreinAtlasCircle

/-!
# The cap inner DtN, part 1: the per-mode DtN of the cylinder-plus-cap profile

Setting (`CapLichnerowiczMode.lean`): the convex cap `capProfile' δ` in the cylinder variable
`s = log|z|`, NS mode `g = u(s) e^{iνθ}` in the frame `(dζ)^{1/2}`, energy density
`H|∂_ζ̄ g|² = ¼ e^{-φ}(u' - νu)²`, mass density `A H |g|² = e^{φ} u²`, mode equation
`u'' = φ' u' + (ν² - νφ' + 4μ e^{2φ}) u` (`capMode_equation_iff`). The cut circle of the matched
capped base is `|z| = r₀`, `s = S = log r₀`, which lies on the flat cylinder `e^{2s} ≥ 2δ²`
(starting at `S₀ = log(√2 δ)`), so the cap disk `|z| < r₀` is a **flat cylinder of length
`T = S - S₀` glued to the convex cap**.

* `capModeEnergyDensity`, **`capMode_energy_eq`** (Green identity of one mode on `[a, S]`):
  `∫_a^S ¼ e^{-φ}(u' - νu)² + μ e^{φ} u² = B(S) - B(a)`, `B = ¼ e^{-φ}(u' - νu) u`;
  **`capMode_energy_tendsto`**: if `B(a) → 0` at the tip, the mode energy of the cap disk is
  `¼ (β - ν) u(S)²`, `β = u'(S)/u(S)` the **1D DtN of the cylinder-plus-cap profile**
  (outward normal `+∂_s`).
* **`capCut_dtN_eq_capDtN`** (the mode block formula): on the flat part the mode equation is
  `u'' = κ² u`, `κ = collarKappa ν μ`; with the Robin coefficient `b = u'(S₀)/u(S₀)` of the cap
  at the start of the flat part, `capDtN κ T b · u(S) = u'(S)`: the cut-circle DtN is the capped
  cylinder DtN `capDtN κ T b` of `NSCylinderDtN.lean` with Robin data from the cap.
* `capCut_robin_nonneg`: `b ≥ 0` (Lichnerowicz positivity, `capLichnerowicz_robin_nonneg`).
* `capDiskEntry β n = ¼ (β n - ν)/w_ν` (`ν = n + ½`, `w = traceWeight`): the trace-normalized
  per-mode entry of the cap disk DtN in the trace coordinates `φₙ = √wₙ gₙ` of `NeckCircle`
  (twist `½`); `capDiskEntry_eq_quad`: `capDiskEntry β n · φ² = ¼(β n - ν) (φ/√w)²`.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CapDtN

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### Green identity of one cap mode -/

/-- The energy-plus-mass density of a cap mode: `¼ e^{-φ}(u' - νu)² + μ e^{φ} u²`. -/
def capModeEnergyDensity (ν μ : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / 4 * Real.exp (-p s) * (u' s - ν * u s) ^ 2 + μ * Real.exp (p s) * u s ^ 2

/-- The boundary flux `B = ¼ e^{-φ}(u' - νu) u`. -/
def capModeBoundary (ν : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / 4 * Real.exp (-p s) * (u' s - ν * u s) * u s

theorem capModeBoundary_hasDerivAt {ν μ s : ℝ} {p p' u u' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s) :
    HasDerivAt (capModeBoundary ν p u u') (capModeEnergyDensity ν μ p u u' s) s := by
  have h := (((hp.neg.exp).const_mul (1 / 4 : ℝ)).mul (hu'.sub (hu.const_mul ν))).mul hu
  unfold capModeBoundary capModeEnergyDensity
  convert h using 1
  have hE : Real.exp (-p s) * Real.exp (2 * p s) = Real.exp (p s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
  linear_combination (-(μ * u s ^ 2)) * hE

/-- **Green identity of one cap mode** on `[a, S]`. -/
theorem capMode_energy_eq {ν μ a S : ℝ} (haS : a ≤ S) {p p' u u' : ℝ → ℝ}
    (hp : ∀ s ∈ Icc a S, HasDerivAt p (p' s) s) (hu : ∀ s ∈ Icc a S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Icc a S, HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s) :
    ∫ s in a..S, capModeEnergyDensity ν μ p u u' s =
      capModeBoundary ν p u u' S - capModeBoundary ν p u u' a := by
  have hd : ∀ s ∈ uIcc a S, HasDerivAt (capModeBoundary ν p u u')
      (capModeEnergyDensity ν μ p u u' s) s := fun s hs => by
    rw [uIcc_of_le haS] at hs
    exact capModeBoundary_hasDerivAt (hp s hs) (hu s hs) (hu' s hs)
  refine integral_eq_sub_of_hasDerivAt hd ?_
  have cp : ContinuousOn p (Icc a S) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have cu : ContinuousOn u (Icc a S) := fun s hs => (hu s hs).continuousAt.continuousWithinAt
  have cu' : ContinuousOn u' (Icc a S) := fun s hs => (hu' s hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn (capModeEnergyDensity ν μ p u u') (Icc a S) := by
    unfold capModeEnergyDensity
    exact ((continuousOn_const.mul (cp.neg.rexp)).mul ((cu'.sub (continuousOn_const.mul cu)).pow 2)).add
      ((continuousOn_const.mul cp.rexp).mul (cu.pow 2))
  exact hc.intervalIntegrable_of_Icc haS

/-- **The mode energy of the cap disk is the DtN quadratic form.** If the boundary flux vanishes
at the tip, `∫_a^S (energy + mass) → B(S)` as `a → -∞`; on the flat cylinder (`φ(S) = 0`) and
`u(S) ≠ 0`, `B(S) = ¼ (β - ν) u(S)²` with `β = u'(S)/u(S)`. -/
theorem capMode_energy_tendsto {ν μ S : ℝ} {p p' u u' : ℝ → ℝ}
    (hp : ∀ s ∈ Iic S, HasDerivAt p (p' s) s) (hu : ∀ s ∈ Iic S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S, HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s)
    (htip : Tendsto (capModeBoundary ν p u u') atBot (𝓝 0)) (hpS : p S = 0) (huS : u S ≠ 0) :
    Tendsto (fun a => ∫ s in a..S, capModeEnergyDensity ν μ p u u' s) atBot
      (𝓝 (1 / 4 * (u' S / u S - ν) * u S ^ 2)) := by
  have hB : capModeBoundary ν p u u' S = 1 / 4 * (u' S / u S - ν) * u S ^ 2 := by
    rw [capModeBoundary, hpS, neg_zero, Real.exp_zero]
    field_simp
  have h := (tendsto_const_nhds (x := capModeBoundary ν p u u' S)).sub htip
  rw [sub_zero] at h
  rw [← hB]
  refine h.congr' ?_
  filter_upwards [eventually_le_atBot S] with a ha
  have sub : Icc a S ⊆ Iic S := Icc_subset_Iic_self
  exact (capMode_energy_eq ha (fun s hs => hp s (sub hs)) (fun s hs => hu s (sub hs))
    (fun s hs => hu' s (sub hs))).symm

/-! ### The cut-circle DtN as a capped cylinder DtN -/

theorem capTau_mono {δ : ℝ} {s t : ℝ} (hst : s ≤ t) : capTau δ s ≤ capTau δ t := by
  unfold capTau
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (sq_nonneg δ)

/-- On the flat part the cap mode equation is `u'' = κ²u`, `κ = collarKappa ν μ`. -/
theorem capMode_flat_eq {δ : ℝ} (hδ : 0 < δ) {ν μ s : ℝ} (hμ : 0 ≤ μ) (h : 2 ≤ capTau δ s)
    (u u' : ℝ → ℝ) :
    capPhiD δ s * u' s + (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s =
      collarKappa ν μ ^ 2 * u s := by
  rw [capPhiD_cyl h, capPhi_cyl hδ h, collarKappa_sq ν hμ]
  simp

/-- **The mode block formula.** Let `u` solve the cap mode equation (`μ ≥ 0`) on `[S₀, S]`, where
`S₀` is on the flat cylinder (`capTau δ S₀ ≥ 2`, hence all of `[S₀, S]` is), and let the cap impose
its Robin relation `u'(S₀) = b u(S₀)` with `b ≥ 0`. Then the cut-circle DtN satisfies
`capDtN κ (S - S₀) b · u(S) = u'(S)`, `κ = collarKappa ν μ`. -/
theorem capCut_dtN_eq_capDtN {δ : ℝ} (hδ : 0 < δ) {ν μ S₀ S b : ℝ} (hμ : 0 < μ) (hS : S₀ ≤ S)
    (hcyl : 2 ≤ capTau δ S₀) (hb : 0 ≤ b) {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Icc S₀ S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Icc S₀ S, HasDerivAt u'
      (capPhiD δ s * u' s + (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s) s)
    (hrobin : u' S₀ = b * u S₀) :
    capDtN (collarKappa ν μ) (S - S₀) b * u S = u' S := by
  have hκ := collarKappa_pos ν hμ
  have hmem : ∀ t ∈ Icc (0 : ℝ) (S - S₀), S - t ∈ Icc S₀ S := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hU : ∀ t ∈ Icc (0 : ℝ) (S - S₀), HasDerivAt (fun t => u (S - t)) (-u' (S - t)) t := by
    intro t ht
    have h := (hu (S - t) (hmem t ht)).comp t ((hasDerivAt_id t).const_sub S)
    simpa using h
  have hU' : ∀ t ∈ Icc (0 : ℝ) (S - S₀), HasDerivAt (fun t => -u' (S - t))
      (collarKappa ν μ ^ 2 * u (S - t)) t := by
    intro t ht
    have h := ((hu' (S - t) (hmem t ht)).comp t ((hasDerivAt_id t).const_sub S)).neg
    have hflat := capMode_flat_eq hδ (ν := ν) hμ.le
      (hcyl.trans (capTau_mono (hmem t ht).1)) u u'
    rw [hflat] at h
    simpa using h
  have h := capDtN_mul_of_ode hκ (by linarith) hb hU hU'
    (by simp only [sub_sub_cancel, neg_mul]; rw [hrobin])
  simpa using h

/-- **The cap Robin coefficient is nonnegative** (Lichnerowicz): for a cap mode solution on
`(-∞, S₀]` with the tip condition, `S₀` on the flat cylinder and `u(S₀) ≠ 0`,
`b = u'(S₀)/u(S₀) ≥ 0` and `u'(S₀) = b u(S₀)`. -/
theorem capCut_robin_nonneg {δ : ℝ} (hδ : 0 < δ) {ν μ S₀ : ℝ} (hμ : 0 ≤ μ) {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Iic S₀, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S₀, HasDerivAt u'
      (capPhiD δ s * u' s + (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s) s)
    (htip : Tendsto (fun s => capConj (capPhi δ) u s *
      capConjD (capPhi δ) (capPhiD δ) u u' s) atBot (𝓝 0))
    (hcyl : 2 ≤ capTau δ S₀) (hS : u S₀ ≠ 0) :
    0 ≤ u' S₀ / u S₀ ∧ u' S₀ = u' S₀ / u S₀ * u S₀ :=
  ⟨(capLichnerowicz_robin_nonneg hδ hμ hu hu' htip hcyl hS).1, by field_simp⟩

/-- `capTau δ (log (√2 δ)) = 2`: the flat cylinder starts at `S₀ = log(√2 δ)`. -/
theorem capTau_log_sqrt_two_mul {δ : ℝ} (hδ : 0 < δ) :
    capTau δ (Real.log (Real.sqrt 2 * δ)) = 2 := by
  have h2 : 0 < Real.sqrt 2 * δ := by positivity
  rw [capTau, show 2 * Real.log (Real.sqrt 2 * δ) = Real.log ((Real.sqrt 2 * δ) ^ 2) by
    rw [Real.log_pow]; push_cast; ring, Real.exp_log (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num)]
  field_simp

/-! ### The trace-normalized per-mode entry -/

/-- **The per-mode cap disk DtN entry** in trace coordinates: `¼ (β n - ν)/w_ν`, `ν = n + ½`,
where `β n` is the cut-circle DtN `u'(S)/u(S)` of mode `n`. -/
def capDiskEntry (β : ℤ → ℝ) (n : ℤ) : ℝ :=
  1 / 4 * (β n - ((n : ℝ) + 1 / 2)) / traceWeight ((n : ℝ) + 1 / 2)

/-- In the trace coordinate `φ = √w g` the entry is the mode energy `¼ (β - ν) g²`. -/
theorem capDiskEntry_eq_quad (β : ℤ → ℝ) (n : ℤ) (φ : ℝ) :
    capDiskEntry β n * φ ^ 2 =
      1 / 4 * (β n - ((n : ℝ) + 1 / 2)) * (φ / Real.sqrt (traceWeight ((n : ℝ) + 1 / 2))) ^ 2 := by
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  rw [div_pow, Real.sq_sqrt hw.le, capDiskEntry]
  field_simp

end ArithCoh.Jorgenson.Gluing.CapDtN
