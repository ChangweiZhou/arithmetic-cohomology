module

public import RequestProject.Jorgenson.Gluing.CapDtNPair
public import RequestProject.Jorgenson.Gluing.CapModeExistVolterra
public import RequestProject.Jorgenson.Gluing.CapModeExistPotential

/-!
# Existence of the cap mode solutions `CapModeSolutions δ μ S`

For every `δ > 0`, `μ ≥ 0` and every cut `S` we construct the data `CapModeSolutions δ μ S`
consumed by `CapDtN{Mode,Operator,Pair}.lean` (no constraint on `S`: the constraints
`log(√2δ) ≤ S`, `capTau δ S₀ = 2` used by `cutDtN_eq` / `capCut_dtN_eq_capDtN` are hypotheses
of those lemmas, not of the data).

Construction, for the NS mode `ν = n + ½`:

* the conjugated equation is `v'' = V_ν v` (`capConjD_hasDerivAt`), and
  `V_ν = n² + q`, `|q(s)| ≤ C e^{2s}` (`capModeQ_bound`);
* `decaying_solution_exists` (Volterra equation from the tip `s = -∞`, Bielecki weight) gives the
  solution `v ~ e^{|n| s}` with `v v' → 0` and `e^{-|n|s} v → 1` at the tip;
* `ne_zero_of_potential_nonneg` (Lichnerowicz `V_ν ≥ 0`, `capModePotential_nonneg`): `v` never
  vanishes;
* undo the conjugation: `u = e^{φ/2} v`, `u' = e^{φ/2}(v' + φ' v/2)`; then `u` solves the mode
  equation of `S + μ` on all of `ℝ`, `capConj φ u = v`, `capConjD φ φ' u u' = v'`, so the tip
  condition is `v v' → 0`.

**`capModeSolutions_exists`**: `Nonempty (CapModeSolutions δ μ S)`; `capModeSolutions` is a
choice of it. Also `capMode_boundary_tendsto` derives the boundary-term-at-the-tip hypothesis
`htip` of `capMode_energy_tendsto` (`B = ¼ e^{-φ}(u' - νu)u → 0`) from the tip condition
`v v' → 0` plus `v → 0` resp. bounded `v` (`|n| > 0` resp. `n = 0`), here shown for the
constructed solutions (`capModeSolutions_boundary_tendsto`).
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.Gluing.CapModeExist

open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CapDtN

/-- The conjugated mode solutions: for every `n` a nonvanishing solution of `v'' = V_ν v` on `ℝ`
with `v v' → 0` and `e^{-|n|s} v → 1` at the tip. -/
theorem capConjMode_exists {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    ∃ v v' : ℝ → ℝ, (∀ s, HasDerivAt v (v' s) s) ∧
      (∀ s, HasDerivAt v'
        (capModePotential ((n : ℝ) + 1 / 2) μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s * v s) s) ∧
      Tendsto (fun s => v s * v' s) atBot (𝓝 0) ∧
      Tendsto (fun s => Real.exp (-(|(n : ℝ)| * s)) * v s) atBot (𝓝 1) ∧
      ∀ s, v s ≠ 0 := by
  obtain ⟨C, hC0, hC⟩ := capModeQ_bound hδ hμ n
  obtain ⟨v, v', hv, hv', htip, hnorm⟩ :=
    decaying_solution_exists (abs_nonneg (n : ℝ)) (capModeQ_continuous hδ μ n) hC0 hC
  have hV : ∀ s, |(n : ℝ)| ^ 2 + capModeQ δ μ n s =
      capModePotential ((n : ℝ) + 1 / 2) μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s := fun s => by
    rw [capModeQ]; ring
  simp_rw [hV] at hv'
  exact ⟨v, v', hv, hv', htip, hnorm, ne_zero_of_potential_nonneg hv hv'
    (fun s => capModePotential_nonneg hμ (capPhiDD_nonpos hδ s)) htip hnorm⟩

/-- Undoing the conjugation: `u = e^{φ/2} v`. -/
def capUnconj (δ : ℝ) (v : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (capPhi δ s / 2) * v s

/-- `u' = e^{φ/2}(v' + φ' v/2)`. -/
def capUnconjD (δ : ℝ) (v v' : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (capPhi δ s / 2) * (v' s + capPhiD δ s * v s / 2)

theorem exp_half_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (fun s => Real.exp (capPhi δ s / 2))
      (Real.exp (capPhi δ s / 2) * (capPhiD δ s / 2)) s :=
  ((capPhi_hasDerivAt hδ s).div_const 2).exp

theorem capUnconj_hasDerivAt {δ : ℝ} (hδ : 0 < δ) {v v' : ℝ → ℝ} {s : ℝ}
    (hv : HasDerivAt v (v' s) s) :
    HasDerivAt (capUnconj δ v) (capUnconjD δ v v' s) s := by
  have h := (exp_half_hasDerivAt hδ s).mul hv
  unfold capUnconj capUnconjD
  convert h using 1
  ring

/-- `u = e^{φ/2} v` solves the mode equation of `S + μ` if `v'' = V_ν v`. -/
theorem capUnconjD_hasDerivAt {δ : ℝ} (hδ : 0 < δ) {ν μ : ℝ} {v v' : ℝ → ℝ} {s : ℝ}
    (hv : HasDerivAt v (v' s) s)
    (hv' : HasDerivAt v' (capModePotential ν μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s * v s) s) :
    HasDerivAt (capUnconjD δ v v')
      (capPhiD δ s * capUnconjD δ v v' s +
        (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * capUnconj δ v s) s := by
  have h := (exp_half_hasDerivAt hδ s).mul (hv'.add (((capPhiD_hasDerivAt hδ s).mul hv).div_const 2))
  unfold capUnconjD
  convert h using 1
  simp only [capModePotential, capUnconj, Pi.add_apply, Pi.mul_apply]
  ring

theorem capConj_capUnconj (δ : ℝ) (v : ℝ → ℝ) : capConj (capPhi δ) (capUnconj δ v) = v := by
  funext s
  rw [capConj, capUnconj, ← mul_assoc, ← Real.exp_add]
  simp

theorem capConjD_capUnconj (δ : ℝ) (v v' : ℝ → ℝ) :
    capConjD (capPhi δ) (capPhiD δ) (capUnconj δ v) (capUnconjD δ v v') = v' := by
  funext s
  have he : Real.exp (-(capPhi δ s / 2)) * Real.exp (capPhi δ s / 2) = 1 := by
    rw [← Real.exp_add]; simp
  rw [capConjD, capUnconj, capUnconjD]
  linear_combination v' s * he

/-- The chosen conjugated mode solution `v` of mode `n`. -/
def capConjV {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) : ℝ → ℝ :=
  Classical.choose (capConjMode_exists hδ hμ n)

/-- Its derivative `v'`. -/
def capConjV' {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec (capConjMode_exists hδ hμ n))

theorem capConjV_spec {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (n : ℤ) :
    (∀ s, HasDerivAt (capConjV hδ hμ n) (capConjV' hδ hμ n s) s) ∧
      (∀ s, HasDerivAt (capConjV' hδ hμ n)
        (capModePotential ((n : ℝ) + 1 / 2) μ (capPhi δ) (capPhiD δ) (capPhiDD δ) s *
          capConjV hδ hμ n s) s) ∧
      Tendsto (fun s => capConjV hδ hμ n s * capConjV' hδ hμ n s) atBot (𝓝 0) ∧
      Tendsto (fun s => Real.exp (-(|(n : ℝ)| * s)) * capConjV hδ hμ n s) atBot (𝓝 1) ∧
      ∀ s, capConjV hδ hμ n s ≠ 0 :=
  Classical.choose_spec (Classical.choose_spec (capConjMode_exists hδ hμ n))

/-- **The cap mode solutions** of `S + μ` on the cap of `capProfile' δ` (any `δ > 0`, `μ ≥ 0`,
any cut `S`): `u n = e^{φ/2} v n` with `v n` the decaying conjugated solution. -/
def capModeSolutions {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) : CapModeSolutions δ μ S where
  u n := capUnconj δ (capConjV hδ hμ n)
  u' n := capUnconjD δ (capConjV hδ hμ n) (capConjV' hδ hμ n)
  hu n s _ := capUnconj_hasDerivAt hδ ((capConjV_spec hδ hμ n).1 s)
  hu' n s _ := capUnconjD_hasDerivAt hδ ((capConjV_spec hδ hμ n).1 s)
    ((capConjV_spec hδ hμ n).2.1 s)
  htip n := by
    rw [capConj_capUnconj, capConjD_capUnconj]
    exact (capConjV_spec hδ hμ n).2.2.1
  hS₀ n := mul_ne_zero (Real.exp_pos _).ne' ((capConjV_spec hδ hμ n).2.2.2.2 _)
  hS n := mul_ne_zero (Real.exp_pos _).ne' ((capConjV_spec hδ hμ n).2.2.2.2 _)

/-- **Existence of the cap mode solutions** for every `δ > 0`, `μ ≥ 0` and cut `S`. -/
theorem capModeSolutions_exists {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) :
    Nonempty (CapModeSolutions δ μ S) :=
  ⟨capModeSolutions hδ hμ S⟩

/-! ### The boundary term at the tip -/

/-- In the conjugated variables, `B = ¼ e^{-φ}(u' - νu)u = ¼(v v' + (φ'/2 - ν) v²)`. -/
theorem capModeBoundary_unconj (δ ν : ℝ) (v v' : ℝ → ℝ) (s : ℝ) :
    capModeBoundary ν (capPhi δ) (capUnconj δ v) (capUnconjD δ v v') s =
      1 / 4 * (v s * v' s + (capPhiD δ s / 2 - ν) * v s ^ 2) := by
  have he : Real.exp (-capPhi δ s) * Real.exp (capPhi δ s / 2) * Real.exp (capPhi δ s / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  rw [capModeBoundary, capUnconj, capUnconjD]
  linear_combination (1 / 4 * (v s * v' s + (capPhiD δ s / 2 - ν) * v s ^ 2)) * he

theorem tendsto_capPhiD_atBot {δ : ℝ} (hδ : 0 < δ) : Tendsto (capPhiD δ) atBot (𝓝 1) := by
  have h1 := ((capTau_tendsto_atBot δ).add_const 1).inv₀ (by norm_num)
  rw [zero_add, inv_one] at h1
  refine h1.congr' ?_
  filter_upwards [(capTau_tendsto_atBot δ).eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with s hs
  rw [capPhiD_cap hδ hs, one_div]

/-- **The boundary-term-at-the-tip hypothesis of `capMode_energy_tendsto`** for the constructed
cap mode solutions: `B = ¼ e^{-φ}(u' - νu)u → 0` as `s → -∞`. -/
theorem capModeSolutions_boundary_tendsto {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) (S : ℝ) (n : ℤ) :
    Tendsto (capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ) ((capModeSolutions hδ hμ S).u n)
      ((capModeSolutions hδ hμ S).u' n)) atBot (𝓝 0) := by
  obtain ⟨-, -, htip, hnorm, -⟩ := capConjV_spec hδ hμ n
  set v := capConjV hδ hμ n
  set v' := capConjV' hδ hμ n
  show Tendsto (capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ) (capUnconj δ v)
    (capUnconjD δ v v')) atBot (𝓝 0)
  rw [show capModeBoundary ((n : ℝ) + 1 / 2) (capPhi δ) (capUnconj δ v) (capUnconjD δ v v') = _ from
    funext (capModeBoundary_unconj δ ((n : ℝ) + 1 / 2) v v')]
  have hD := tendsto_capPhiD_atBot hδ
  rcases eq_or_ne n 0 with rfl | hn
  · -- `n = 0`: `v → 1`, `φ'/2 - ½ → 0`
    have hv : Tendsto v atBot (𝓝 1) := by simpa using hnorm
    have h := (htip.add (((hD.div_const 2).sub_const ((0 : ℤ) + 1 / 2 : ℝ)).mul (hv.pow 2))).const_mul
      (1 / 4 : ℝ)
    norm_num at h
    simpa using h
  · -- `n ≠ 0`: `v = e^{|n|s} (e^{-|n|s} v) → 0`
    have hpos : 0 < |(n : ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    have he : Tendsto (fun s => Real.exp (|(n : ℝ)| * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hpos)
    have hv : Tendsto v atBot (𝓝 0) := by
      have := he.mul hnorm
      rw [zero_mul] at this
      refine this.congr fun s => ?_
      rw [← mul_assoc, ← Real.exp_add]; simp
    have h := (htip.add (((hD.div_const 2).sub_const ((n : ℝ) + 1 / 2)).mul (hv.pow 2))).const_mul
      (1 / 4 : ℝ)
    simpa using h

/-- **The mode energy of the cap disk** for the constructed solutions (cut `S` on the flat
cylinder): `∫_a^S (energy + mass) → ¼(cutDtN n - ν) u(S)²` as `a → -∞`. -/
theorem capModeSolutions_energy_tendsto {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) {S : ℝ}
    (hcyl : 2 ≤ capTau δ S) (n : ℤ) :
    Tendsto (fun a => ∫ s in a..S, capModeEnergyDensity ((n : ℝ) + 1 / 2) μ (capPhi δ)
        ((capModeSolutions hδ hμ S).u n) ((capModeSolutions hδ hμ S).u' n) s) atBot
      (𝓝 (1 / 4 * ((capModeSolutions hδ hμ S).cutDtN n - ((n : ℝ) + 1 / 2)) *
        (capModeSolutions hδ hμ S).u n S ^ 2)) :=
  capMode_energy_tendsto (fun s _ => capPhi_hasDerivAt hδ s) ((capModeSolutions hδ hμ S).hu n)
    ((capModeSolutions hδ hμ S).hu' n) (capModeSolutions_boundary_tendsto hδ hμ S n)
    (capPhi_cyl hδ hcyl) ((capModeSolutions hδ hμ S).hS n)

end ArithCoh.Jorgenson.Gluing.CapModeExist
