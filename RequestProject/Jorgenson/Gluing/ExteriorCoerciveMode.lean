module

public import RequestProject.Jorgenson.Gluing.CapCutResidual

/-!
# Exterior coercivity, part 1: the cap DtN is dominated by `nsHalfD` up to `μ`

For the decaying cap mode solutions of `S + μ` on the cap disk `s ≤ S` of `capProfile' δ` (cut on
the flat cylinder):

* `capPhi_nonpos`: the conformal exponent of the convex cap is `≤ 0` (`φ'' ≤ 0`, `φ' = 0` on the
  flat cylinder, so `φ' ≥ 0` and `φ ≤ φ(flat) = 0`);
* **`capMode_flux_le`** (the holomorphic test function): for a mode `ν ≥ ½`, testing the mode
  equation against `g(s) = u(S) e^{ν(s - S)}` (which satisfies `g' = ν g`, i.e. `∂̄ g = 0`) gives
  `¼(u'(S) − ν u(S)) u(S) ≤ μ u(S)²`;
* **`capDiskEntry_le_mu`**: hence `capDiskEntry cutDtN n ≤ μ` for every mode `n ≥ 0` (`ν > 0`);
* `abs_capDiskEntry_le_unif`: `|capDiskEntry cutDtN n| ≤ capUnifBound T₀` for all `n` and all
  `0 < μ ≤ 1` (flat-cylinder length `≥ T₀ > 0`), **uniformly as `μ → 0`**;
* **`inner_capDiskOp₂_le_nsHalfD`**: `⟪R_cap(μ) φ, φ⟫ ≤ 8 capUnifBound T₀ · nsHalfD φ + 2π μ ‖φ‖²`
  for `0 < μ ≤ 1`.

So the cap DtN energy is controlled by the half NS energy `nsHalfD` (which vanishes on the
holomorphic modes `ν > 0`), up to an error `O(μ)` that disappears as `μ → 0`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real Topology
open Set Filter MeasureTheory intervalIntegral

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorGap

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CappedInputs
open ArithCoh.Jorgenson.Gluing.CapDtN ArithCoh.Jorgenson.Gluing.CapModeExist
open ArithCoh.Jorgenson.Gluing.NeckTrace

/-! ### The conformal exponent of the convex cap is nonpositive -/

theorem capPhiD_nonneg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : 0 ≤ capPhiD δ s := by
  have hanti : Antitone (capPhiD δ) :=
    antitone_of_hasDerivAt_nonpos (capPhiD_hasDerivAt hδ) (capPhiDD_nonpos hδ)
  set t := max s (Real.log (Real.sqrt 2 * δ))
  have ht : 2 ≤ capTau δ t := by
    rw [← capTau_log_sqrt_two_mul hδ]; exact capTau_mono (le_max_right _ _)
  rw [← capPhiD_cyl ht]
  exact hanti (le_max_left _ _)

theorem capPhi_nonpos {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : capPhi δ s ≤ 0 := by
  have hmono : Monotone (capPhi δ) :=
    monotone_of_hasDerivAt_nonneg (capPhi_hasDerivAt hδ) (capPhiD_nonneg hδ)
  set t := max s (Real.log (Real.sqrt 2 * δ))
  have ht : 2 ≤ capTau δ t := by
    rw [← capTau_log_sqrt_two_mul hδ]; exact capTau_mono (le_max_right _ _)
  rw [← capPhi_cyl hδ ht]
  exact hmono (le_max_left _ _)

/-! ### The holomorphic test function -/

/-- The cross flux `¼ e^{-φ}(u' − νu) g` with `g = c e^{ν(s − S)}`. -/
def capCrossFlux (ν S c : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  1 / 4 * Real.exp (-p s) * (u' s - ν * u s) * (c * Real.exp (ν * (s - S)))

theorem capCrossFlux_hasDerivAt {ν μ S c s : ℝ} {p p' u u' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s) :
    HasDerivAt (capCrossFlux ν S c p u u')
      (μ * Real.exp (p s) * u s * (c * Real.exp (ν * (s - S)))) s := by
  have hg : HasDerivAt (fun s => c * Real.exp (ν * (s - S)))
      (c * (Real.exp (ν * (s - S)) * (ν * 1))) s :=
    ((((hasDerivAt_id s).sub_const S).const_mul ν).exp).const_mul c
  have h := (((hp.neg.exp).const_mul (1 / 4 : ℝ)).mul (hu'.sub (hu.const_mul ν))).mul hg
  unfold capCrossFlux
  convert h using 1
  have hE : Real.exp (-p s) * Real.exp (2 * p s) = Real.exp (p s) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply]
  linear_combination (-(μ * u s * (c * Real.exp (ν * (s - S))))) * hE

/-- **The holomorphic test function bound.** For a solution of the cap mode equation of a mode
`ν ≥ ½` on `(-∞, S]`, with `φ ≤ 0`, `φ(S) = 0`, and both fluxes vanishing at the tip:
`¼(u'(S) − ν u(S)) u(S) ≤ μ u(S)²`. -/
theorem capMode_flux_le {ν μ S : ℝ} (hμ : 0 ≤ μ) (hν : 1 / 2 ≤ ν) {p p' u u' : ℝ → ℝ}
    (hp : ∀ s ∈ Iic S, HasDerivAt p (p' s) s) (hu : ∀ s ∈ Iic S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S, HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s)
    (hpS : p S = 0) (hple : ∀ s, s ≤ S → p s ≤ 0)
    (htip : Tendsto (capModeBoundary ν p u u') atBot (𝓝 0))
    (htipg : Tendsto (capCrossFlux ν S (u S) p u u') atBot (𝓝 0)) :
    1 / 4 * (u' S - ν * u S) * u S ≤ μ * u S ^ 2 := by
  set X := 1 / 4 * (u' S - ν * u S) * u S
  have hBS : capModeBoundary ν p u u' S = X := by
    simp only [capModeBoundary, hpS, neg_zero, Real.exp_zero, X]; ring
  have hGS : capCrossFlux ν S (u S) p u u' S = X := by
    simp only [capCrossFlux, hpS, neg_zero, Real.exp_zero, sub_self, mul_zero, X]; ring
  -- the inequality at a finite left end `a`
  have key : ∀ a, a ≤ S → X - capCrossFlux ν S (u S) p u u' a ≤
      1 / 2 * (X - capModeBoundary ν p u u' a) + 1 / 2 * (μ * u S ^ 2) := by
    intro a ha
    have sub : Icc a S ⊆ Iic S := Icc_subset_Iic_self
    have cp : ContinuousOn p (Icc a S) := fun s hs => (hp s (sub hs)).continuousAt.continuousWithinAt
    have cu : ContinuousOn u (Icc a S) := fun s hs => (hu s (sub hs)).continuousAt.continuousWithinAt
    have cu' : ContinuousOn u' (Icc a S) :=
      fun s hs => (hu' s (sub hs)).continuousAt.continuousWithinAt
    set g : ℝ → ℝ := fun s => u S * Real.exp (ν * (s - S))
    have cg : ContinuousOn g (Icc a S) := by fun_prop
    -- the energy identity
    have hE := capMode_energy_eq ha (fun s hs => hp s (sub hs)) (fun s hs => hu s (sub hs))
      (fun s hs => hu' s (sub hs))
    rw [hBS] at hE
    -- the cross identity
    have hdC : ∀ s ∈ uIcc a S, HasDerivAt (capCrossFlux ν S (u S) p u u')
        (μ * Real.exp (p s) * u s * g s) s := fun s hs => by
      rw [uIcc_of_le ha] at hs
      exact capCrossFlux_hasDerivAt (hp s (sub hs)) (hu s (sub hs)) (hu' s (sub hs))
    have ciC : ContinuousOn (fun s => μ * Real.exp (p s) * u s * g s) (Icc a S) :=
      ((continuousOn_const.mul cp.rexp).mul cu).mul cg
    have hC := integral_eq_sub_of_hasDerivAt hdC (ciC.intervalIntegrable_of_Icc ha)
    rw [hGS] at hC
    -- the test function integral
    set G : ℝ → ℝ := fun s => μ * Real.exp (p s) * g s ^ 2
    have ciG : ContinuousOn G (Icc a S) := (continuousOn_const.mul cp.rexp).mul (cg.pow 2)
    have ciE : ContinuousOn (capModeEnergyDensity ν μ p u u') (Icc a S) := by
      unfold capModeEnergyDensity
      exact ((continuousOn_const.mul (cp.neg.rexp)).mul ((cu'.sub (continuousOn_const.mul cu)).pow
        2)).add ((continuousOn_const.mul cp.rexp).mul (cu.pow 2))
    have ciX : ContinuousOn (fun s => μ * u S ^ 2 * Real.exp (s - S)) (Icc a S) := by fun_prop
    have hpt : ∀ s ∈ Icc a S, μ * Real.exp (p s) * u s * g s ≤
        1 / 2 * capModeEnergyDensity ν μ p u u' s + 1 / 2 * G s := by
      intro s _
      have h1 : 0 ≤ μ * Real.exp (p s) * (u s - g s) ^ 2 := by positivity
      have h2 : 0 ≤ 1 / 4 * Real.exp (-p s) * (u' s - ν * u s) ^ 2 := by positivity
      simp only [capModeEnergyDensity, G]
      nlinarith
    have hGle : ∀ s ∈ Icc a S, G s ≤ μ * u S ^ 2 * Real.exp (s - S) := by
      intro s hs
      have he1 : Real.exp (p s) ≤ 1 := Real.exp_le_one_iff.2 (hple s hs.2)
      have he2 : Real.exp (ν * (s - S)) ^ 2 ≤ Real.exp (s - S) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
        have : s - S ≤ 0 := by linarith [hs.2]
        push_cast; nlinarith
      simp only [G, g, mul_pow]
      have hu2 := sq_nonneg (u S)
      have hx := sq_nonneg (Real.exp (ν * (s - S)))
      calc μ * Real.exp (p s) * (u S ^ 2 * Real.exp (ν * (s - S)) ^ 2)
          ≤ μ * 1 * (u S ^ 2 * Real.exp (s - S)) := by gcongr
        _ = μ * u S ^ 2 * Real.exp (s - S) := by ring
    have hX : ∫ s in a..S, μ * u S ^ 2 * Real.exp (s - S) ≤ μ * u S ^ 2 := by
      have hd : ∀ s ∈ uIcc a S, HasDerivAt (fun s => μ * u S ^ 2 * Real.exp (s - S))
          (μ * u S ^ 2 * Real.exp (s - S)) s := fun s _ => by
        simpa using (((hasDerivAt_id s).sub_const S).exp).const_mul (μ * u S ^ 2)
      rw [integral_eq_sub_of_hasDerivAt hd (ciX.intervalIntegrable_of_Icc ha), sub_self,
        Real.exp_zero, mul_one]
      have : 0 ≤ μ * u S ^ 2 * Real.exp (a - S) := by positivity
      linarith
    have i1 : ∫ s in a..S, μ * Real.exp (p s) * u s * g s ≤
        ∫ s in a..S, (1 / 2 * capModeEnergyDensity ν μ p u u' s + 1 / 2 * G s) :=
      integral_mono_on ha (ciC.intervalIntegrable_of_Icc ha)
        (((continuousOn_const.mul ciE).add (continuousOn_const.mul ciG)).intervalIntegrable_of_Icc
          ha) hpt
    have i2 : ∫ s in a..S, G s ≤ ∫ s in a..S, μ * u S ^ 2 * Real.exp (s - S) :=
      integral_mono_on ha (ciG.intervalIntegrable_of_Icc ha) (ciX.intervalIntegrable_of_Icc ha)
        hGle
    have hsplit : ∫ s in a..S, (1 / 2 * capModeEnergyDensity ν μ p u u' s + 1 / 2 * G s) =
        1 / 2 * (∫ s in a..S, capModeEnergyDensity ν μ p u u' s) + 1 / 2 * ∫ s in a..S, G s := by
      rw [integral_add ((ciE.intervalIntegrable_of_Icc ha).const_mul (1 / 2))
        ((ciG.intervalIntegrable_of_Icc ha).const_mul (1 / 2)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    rw [hsplit] at i1
    linarith
  -- let `a → -∞`
  have hlim : Tendsto (fun a => X - capCrossFlux ν S (u S) p u u' a) atBot (𝓝 (X - 0)) :=
    tendsto_const_nhds.sub htipg
  have hlim2 : Tendsto (fun a => 1 / 2 * (X - capModeBoundary ν p u u' a) +
      1 / 2 * (μ * u S ^ 2)) atBot (𝓝 (1 / 2 * (X - 0) + 1 / 2 * (μ * u S ^ 2))) :=
    ((tendsto_const_nhds.sub htip).const_mul _).add tendsto_const_nhds
  have := le_of_tendsto_of_tendsto hlim hlim2
    (by filter_upwards [eventually_le_atBot S] with a ha using key a ha)
  linarith

/-! ### The constructed cap mode solutions -/

/-- **The tip limit of the cross flux** for the constructed decaying solutions, modes `n ≥ 0`. -/
theorem capModeSolutions_crossFlux_tendsto {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) {n : ℤ}
    (hn : 0 ≤ n) (c : ℝ) :
    Tendsto (capCrossFlux ((n : ℝ) + 1 / 2) S c (capPhi δ) ((capModeSolutions hδ hμ S).u n)
      ((capModeSolutions hδ hμ S).u' n)) atBot (𝓝 0) := by
  obtain ⟨-, -, -, hnorm, hne⟩ := capConjV_spec hδ hμ n
  set v := capConjV hδ hμ n
  have hB := capModeSolutions_boundary_tendsto hδ hμ S n
  set u := (capModeSolutions hδ hμ S).u n
  set u' := (capModeSolutions hδ hμ S).u' n
  have hu : ∀ s, u s = Real.exp (capPhi δ s / 2) * v s := fun s => rfl
  have hn' : |(n : ℝ)| = n := abs_of_nonneg (by exact_mod_cast hn)
  rw [hn'] at hnorm
  -- the ratio `g/u`
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hratio : ∀ s, capCrossFlux ν S c (capPhi δ) u u' s =
      capModeBoundary ν (capPhi δ) u u' s *
        (c * Real.exp (-(ν * S)) * Real.exp ((Real.log δ - capLog (capTau δ s) / 2) / 2) /
          (Real.exp (-((n : ℝ) * s)) * v s)) := by
    intro s
    have hv := hne s
    have h1 : Real.exp (ν * (s - S)) = Real.exp (capPhi δ s / 2) * (Real.exp (-(ν * S)) *
        Real.exp ((Real.log δ - capLog (capTau δ s) / 2) / 2) / Real.exp (-((n : ℝ) * s))) := by
      rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1
      simp only [capPhi, ν]; ring
    simp only [capCrossFlux, capModeBoundary, hu]
    rw [h1]
    field_simp
  have hτ : Tendsto (fun s => capLog (capTau δ s)) atBot (𝓝 (capLog 0)) :=
    ((capLog_hasDerivAt (t := 0) (by norm_num)).continuousAt.tendsto).comp
      (capTau_tendsto_atBot δ)
  have hR : Tendsto (fun s => c * Real.exp (-(ν * S)) *
      Real.exp ((Real.log δ - capLog (capTau δ s) / 2) / 2) / (Real.exp (-((n : ℝ) * s)) * v s))
      atBot (𝓝 (c * Real.exp (-(ν * S)) * Real.exp ((Real.log δ - capLog 0 / 2) / 2) / 1)) := by
    refine Tendsto.div (tendsto_const_nhds.mul ?_) hnorm one_ne_zero
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.sub (hτ.div_const 2)).div_const 2))
  have h := hB.mul hR
  rw [zero_mul] at h
  exact h.congr fun s => (hratio s).symm

/-- **`capDiskEntry cutDtN n ≤ μ` for the holomorphic modes `n ≥ 0`.** -/
theorem capDiskEntry_le_mu {δ μ S : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (hS : 2 ≤ capTau δ S) {n : ℤ}
    (hn : 0 ≤ n) : capDiskEntry (capModeSolutions hδ hμ S).cutDtN n ≤ μ := by
  set C := capModeSolutions hδ hμ S
  have hν : (1 / 2 : ℝ) ≤ (n : ℝ) + 1 / 2 := by
    have : (0 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hle : ∀ s, s ≤ S → capPhi δ s ≤ 0 := fun s _ => capPhi_nonpos hδ s
  have h := capMode_flux_le hμ hν (fun s _ => capPhi_hasDerivAt hδ s) (C.hu n) (C.hu' n)
    (capPhi_cyl hδ hS) hle (capModeSolutions_boundary_tendsto hδ hμ S n)
    (capModeSolutions_crossFlux_tendsto hδ hμ S hn (C.u n S))
  have hu := C.hS n
  have hu2 : 0 < C.u n S ^ 2 := by positivity
  have hβ : 1 / 4 * (C.cutDtN n - ((n : ℝ) + 1 / 2)) ≤ μ := by
    have e : 1 / 4 * (C.u' n S - ((n : ℝ) + 1 / 2) * C.u n S) * C.u n S =
        1 / 4 * (C.cutDtN n - ((n : ℝ) + 1 / 2)) * C.u n S ^ 2 := by
      rw [CapModeSolutions.cutDtN]; field_simp
    rw [e] at h
    exact le_of_mul_le_mul_right h hu2
  have hw1 : 1 ≤ traceWeight ((n : ℝ) + 1 / 2) := le_max_left _ _
  rw [capDiskEntry, div_le_iff₀ (by linarith)]
  nlinarith

/-! ### A bound uniform as `μ → 0` -/

/-- The entry bound uniform in `0 < μ ≤ 1` at flat-cylinder length `≥ T₀`. -/
def capUnifBound (T₀ : ℝ) : ℝ := 1 / 4 * (6 / (1 - Real.exp (-T₀)) + 1)

theorem capUnifBound_nonneg {T₀ : ℝ} (hT₀ : 0 < T₀) : 0 ≤ capUnifBound T₀ := by
  have : Real.exp (-T₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have : 0 < 1 - Real.exp (-T₀) := by linarith
  unfold capUnifBound; positivity

theorem half_le_abs_nu (n : ℤ) : (1 / 2 : ℝ) ≤ |(n : ℝ) + 1 / 2| := by
  rcases le_or_gt 0 n with h | h
  · have : (0 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]; linarith

/-- **The cap disk entries are bounded uniformly in `0 < μ ≤ 1`** (using `κ ≥ |ν| ≥ ½`). -/
theorem abs_capDiskEntry_le_unif {δ μ S T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT₀ : 0 < T₀) (hS : T₀ ≤ S - Real.log (Real.sqrt 2 * δ)) (C : CapModeSolutions δ μ S)
    (n : ℤ) : |capDiskEntry C.cutDtN n| ≤ capUnifBound T₀ := by
  have hS' : Real.log (Real.sqrt 2 * δ) < S := by linarith
  set T := S - Real.log (Real.sqrt 2 * δ)
  set q₀ := Real.exp (-T₀)
  have hq₀ : q₀ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hq₀0 : 0 < 1 - q₀ := by linarith
  unfold capUnifBound
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hνh : 1 / 2 ≤ |ν| := half_le_abs_nu n
  have hκν : |ν| ≤ κ := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h4 : Real.sqrt (4 * μ) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hκu : κ ≤ |ν| + Real.sqrt (4 * μ) := collarKappa_le_abs_add ν hμ.le
  have hb := C.robin_nonneg hδ hμ.le hS'.le n
  have hβ : C.cutDtN n = capDtN κ T (C.robin n) := by
    rw [C.cutDtN_eq hδ hμ hS'.le n]; rfl
  set rr := capReflection κ T (C.robin n)
  have hr : |rr| ≤ q₀ := (abs_capReflection_le hκ hb).trans
    (Real.exp_le_exp.mpr (by nlinarith))
  have h1r : 1 - q₀ ≤ 1 + rr := by linarith [neg_abs_le rr]
  have hβb : |C.cutDtN n| ≤ 2 * κ / (1 - q₀) := by
    have h2 : |1 - rr| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [abs_le.1 (hr.trans hq₀.le)]
    have h3 : |1 - rr| * (1 - q₀) ≤ 2 * (1 + rr) :=
      mul_le_mul h2 h1r (by linarith) (by norm_num)
    have e : C.cutDtN n = κ * (1 - rr) / (1 + rr) := hβ
    rw [e, abs_div, abs_mul, abs_of_pos hκ, abs_of_pos (by linarith : 0 < 1 + rr),
      div_le_div_iff₀ (by linarith) hq₀0]
    nlinarith [abs_nonneg (1 - rr)]
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hwν : |ν| ≤ traceWeight ν := le_max_right _ _
  have hw := traceWeight_pos ν
  rw [capDiskEntry, abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_le_iff₀ hw]
  have hsub : |C.cutDtN n - ν| ≤ 2 * κ / (1 - q₀) + |ν| := (abs_sub _ _).trans (by linarith)
  have hk2 : 2 * κ / (1 - q₀) ≤ 6 / (1 - q₀) * traceWeight ν := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hq₀0]
    nlinarith
  nlinarith

/-- `nsHalfEntry n ≥ ⅛` on the antiholomorphic modes `n < 0`. -/
theorem nsHalfEntry_ge_of_neg {n : ℤ} (hn : n < 0) : 1 / 8 ≤ nsHalfEntry n := by
  have hνh := half_le_abs_nu n
  have hν : (n : ℝ) + 1 / 2 < 0 := by
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  have hwle : traceWeight ((n : ℝ) + 1 / 2) ≤ 2 * |(n : ℝ) + 1 / 2| :=
    max_le (by linarith) (by linarith [abs_nonneg ((n : ℝ) + 1 / 2)])
  unfold nsHalfEntry
  rw [le_div_iff₀ hw, abs_of_neg hν]
  rw [abs_of_neg hν] at hwle
  nlinarith

/-- **The combined entry bound**: `capDiskEntry cutDtN n ≤ 8 K nsHalfEntry n + μ`. -/
theorem capDiskEntry_le_nsHalf {δ μ S T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT₀ : 0 < T₀) (hS : T₀ ≤ S - Real.log (Real.sqrt 2 * δ)) (n : ℤ) :
    capDiskEntry (capModeSolutions hδ hμ.le S).cutDtN n ≤
      8 * capUnifBound T₀ * nsHalfEntry n + μ := by
  have hK := capUnifBound_nonneg hT₀
  have hns := nsHalfEntry_nonneg n
  rcases le_or_gt 0 n with h | h
  · have hcyl : 2 ≤ capTau δ S := by
      rw [← capTau_log_sqrt_two_mul hδ]
      exact capTau_mono (by linarith)
    have := capDiskEntry_le_mu hδ hμ.le hcyl h
    nlinarith
  · have h1 := le_of_abs_le (abs_capDiskEntry_le_unif hδ hμ hμ1 hT₀ hS
      (capModeSolutions hδ hμ.le S) n)
    have h2 := nsHalfEntry_ge_of_neg h
    nlinarith

/-- **The cap DtN energy is controlled by `nsHalfD` up to `O(μ)`**, uniformly in `0 < μ ≤ 1`. -/
theorem inner_capDiskOp₂_le_nsHalfD {δ μ S₁ S₂ T₀ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    (hT₀ : 0 < T₀) (hS₁ : T₀ ≤ S₁ - Real.log (Real.sqrt 2 * δ))
    (hS₂ : T₀ ≤ S₂ - Real.log (Real.sqrt 2 * δ)) (φ : TwoCircleTraceSpace) :
    ⟪capDiskOp₂ (capModeSolutions hδ hμ.le S₁) (capModeSolutions hδ hμ.le S₂) φ, φ⟫_ℝ ≤
      8 * capUnifBound T₀ * nsHalfD φ + 2 * π * μ * ‖φ‖ ^ 2 := by
  have hK := capUnifBound_nonneg hT₀
  -- one circle
  have one : ∀ {S' : ℝ}, T₀ ≤ S' - Real.log (Real.sqrt 2 * δ) → ∀ x : CircleTraceSpace,
      ⟪Realify.map (lpMul (capDiskEntry (capModeSolutions hδ hμ.le S').cutDtN)) x, x⟫_ℝ ≤
        8 * capUnifBound T₀ * ⟪Realify.map (lpMul nsHalfEntry) x, x⟫_ℝ + μ * ‖x‖ ^ 2 := by
    intro S' hS' x
    have hd := abs_capDiskEntry_le_unif hδ hμ hμ1 hT₀ hS' (capModeSolutions hδ hμ.le S')
    have h1 := hasSum_inner_map_lpMul hd x
    have h2 := (hasSum_inner_map_lpMul abs_nsHalfEntry_le x).mul_left (8 * capUnifBound T₀)
    have hone : ∀ n : ℤ, |(fun _ : ℤ => (1 : ℝ)) n| ≤ 1 := fun _ => by simp
    have h3 := (hasSum_inner_map_lpMul hone x).mul_left μ
    have h4 := inner_map_lpMul_le_norm hone x
    have hle := hasSum_le (fun n => by
      have := capDiskEntry_le_nsHalf hδ hμ hμ1 hT₀ hS' n
      have hs := sq_nonneg ‖(Realify.down x : lp (fun _ : ℤ => ℂ) 2) n‖
      show capDiskEntry _ n * _ ≤ 8 * capUnifBound T₀ * (nsHalfEntry n * _) + μ * (1 * _)
      nlinarith) h1 (h2.add h3)
    nlinarith
  rw [inner_capDiskOp₂, nsHalfD_eq, WithLp.prod_norm_sq_eq_of_L2]
  have a1 := one hS₁ φ.fst
  have a2 := one hS₂ φ.snd
  have hpi : 0 < 2 * π := by positivity
  nlinarith

end ArithCoh.Jorgenson.Gluing.ExteriorGap
