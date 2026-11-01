module

public import RequestProject.Jorgenson.Gluing.CapLichnerowiczProfile
public import RequestProject.Jorgenson.Gluing.NSCylinderDtN

/-!
# Separation of variables for the NS spin operator on the convex cap; `b_ν ≥ 0`

## Setting and normalization (checked against the code)

The branch's spin operator is `S = ∂̄*∂̄` on the line with coefficient metric `H = A^{-1/2}`
(`SpinPolyakov.lean`: `H.weight = 1/√A`), the `L²` density `A H |f|²`
(`complexFibreSupportedLinePairingDensity`) and the energy density `H |∂_z̄ f|²`
(`complexFibreLineDbarEnergyDensity`, `localDbar f = ½(Df(1) + i Df(i))`). Its Friedrichs operator
is therefore `S f = -(A H)⁻¹ ∂_z (H ∂_z̄ f)`; on the flat cylinder (`A = H = 1`) this is
`-∂∂̄ = ¼Δ`, the branch normalization of `NSCylinderDtN.lean`. Since `H = A^{-1/2}`, the frame is
`(dz)^{1/2}` (`|(dz)^{1/2}|² = A^{-1/2}`, as in `S_CUSP_SPIKE.md` §2, `|(dz)^{1/2}|² = y`).

On the cap use `ζ = log z = s + iθ`; then `A_ζ = e^{2φ(s)}` (`exp_two_capPhi`), `H_ζ = e^{-φ}`, and
the NS modes of the coefficient in the frame `(dζ)^{1/2}` are `g = u(s) e^{iνθ}`, `ν ∈ ½ + ℤ`.

## The computation

* `localDbar_capModeFn`, `localDz_capModeFn`: `∂_ζ̄ (u e^{iνθ}) = ½(u' - νu) e^{iνθ}`,
  `∂_ζ (w e^{iνθ}) = ½(w' + νw) e^{iνθ}` (literal `localDbar` of the code).
* `capMode_separation`: `(S + μ) g = [-e^{-φ}(W' + νW)/2 + μ u] e^{iνθ}`, `W = e^{-φ}(u' - νu)/2`,
  and `capMode_equation_iff`: `(S + μ) g = 0` in mode `ν` iff
  `u'' = φ' u' + (ν² - νφ' + 4μ e^{2φ}) u`.
* `capConjD_hasDerivAt`: with `v = e^{-φ/2} u` (the unitary coefficient `H^{1/2} g`),
  `v'' = V_ν v`, **`V_ν = (ν - φ'/2)² - φ''/2 + 4μ e^{2φ}`**
  `= ν² - νφ' + φ'²/4 - φ''/2 + 4μe^{2φ}`. (The earlier guess `… + φ''/2 - φ'²/4` has the wrong
  sign in both curvature terms: it is the conjugation for the dual metric `H = A^{+1/2}`.)
  Since `-φ''/2 = ½ K e^{2φ}` (`capProfile'_curvature_eq`) this is the mode form of the
  Lichnerowicz formula; `V_ν ≥ 0` for **every** real `ν` and `μ ≥ 0` (`capModePotential_nonneg`),
  so no small-`|ν|` problem arises. Form version: `capMode_energy_density`
  (`H|∂_ζ̄ g|² = ¼(v' - (ν - φ'/2) v)²`) and `capModePotential_eq_riccati`
  (`V_ν = w² + w' + 4μe^{2φ}`, `w = ν - φ'/2`).
* `capLichnerowicz_robin_nonneg`: for the actual cap `φ = capPhi δ` (concave by
  `capPhiDD_nonpos`), at any point `S` of the flat cylinder (`e^{2S} ≥ 2δ²`, where `u = v`,
  `u' = v'`), a mode solution with `v v' → 0` at the tip `s → -∞` has
  `b_ν = u'(S)/u(S) ≥ 0` (proved via `capRobin_nonneg_of_potential` after `t = -s`). In the
  convention of `capDtN` (`t = -s` increasing into the cap, `ũ(t) = u(-t)`):
  `ũ'(-S) = -b_ν ũ(-S)`.
* `capTip_of_regular`: the tip condition `v v' → 0` holds whenever, near the tip,
  `u(s) = e^{s/2} F(e^s)` with `F, F'` bounded (`F` = the angular mode `ν - ½` of the coefficient
  `f` of a section `f (dz)^{1/2}` smooth at `z = 0`, since `(dz)^{1/2} = z^{1/2}(dζ)^{1/2}`).
* `capLichnerowicz_abs_capDtN_sub_le`, `capLichnerowicz_nsCap_sum_le`: the hypotheses
  `b ≥ 0` of `abs_capDtN_sub_le` and `nsCap_sum_le` discharged for the cap's mode solutions.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace ArithCoh.Jorgenson.Gluing

open ArithCoh.Archimedean

/-! ### Wirtinger derivatives of an angular mode -/

/-- The `ν`-mode `g(ζ) = u(Re ζ) e^{iν Im ζ}` on the cylinder `ζ = s + iθ`. -/
def capModeFn (ν : ℝ) (u : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  (u ζ.re : ℂ) * Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I)

/-- The holomorphic Wirtinger coefficient `½(Df(1) - i Df(i))`. -/
def localDz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)

theorem capModeFn_hasFDerivAt {ν : ℝ} {u : ℝ → ℝ} {d : ℝ} {ζ : ℂ}
    (hu : HasDerivAt u d ζ.re) :
    HasFDerivAt (capModeFn ν u)
      ((u ζ.re : ℂ) • ((Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I)) •
          ((Complex.ofRealCLM.comp (ν • Complex.imCLM)).smulRight Complex.I)) +
        (Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I)) •
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
            Complex.reCLM))) ζ := by
  have h1 : HasFDerivAt (fun w : ℂ => (u w.re : ℂ))
      (Complex.ofRealCLM.comp ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d).comp
        Complex.reCLM)) ζ :=
    Complex.ofRealCLM.hasFDerivAt.comp ζ (hu.hasFDerivAt.comp ζ Complex.reCLM.hasFDerivAt)
  have hlin : HasFDerivAt (fun w : ℂ => ((ν * w.im : ℝ) : ℂ) * Complex.I)
      ((Complex.ofRealCLM.comp (ν • Complex.imCLM)).smulRight Complex.I) ζ := by
    have : (fun w : ℂ => ((ν * w.im : ℝ) : ℂ) * Complex.I) =
        fun w => ((Complex.ofRealCLM.comp (ν • Complex.imCLM)).smulRight Complex.I) w := by
      funext w; simp
    rw [this]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 := hlin.cexp
  exact h1.mul h2

theorem capModeFn_fderiv_one {ν : ℝ} {u : ℝ → ℝ} {d : ℝ} {ζ : ℂ}
    (hu : HasDerivAt u d ζ.re) :
    fderiv ℝ (capModeFn ν u) ζ 1 =
      (d : ℂ) * Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I) := by
  rw [(capModeFn_hasFDerivAt hu).fderiv]
  simp [mul_comm]

theorem capModeFn_fderiv_I {ν : ℝ} {u : ℝ → ℝ} {d : ℝ} {ζ : ℂ}
    (hu : HasDerivAt u d ζ.re) :
    fderiv ℝ (capModeFn ν u) ζ Complex.I =
      (u ζ.re : ℂ) * (ν * Complex.I) * Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I) := by
  rw [(capModeFn_hasFDerivAt hu).fderiv]
  simp
  ring

/-- **`∂̄` of a mode**: `∂_ζ̄ (u e^{iνθ}) = ½(u' - νu) e^{iνθ}` (the code's `localDbar`). -/
theorem localDbar_capModeFn {ν : ℝ} {u : ℝ → ℝ} {d : ℝ} {ζ : ℂ}
    (hu : HasDerivAt u d ζ.re) :
    localDbar (capModeFn ν u) ζ =
      (((d - ν * u ζ.re) / 2 : ℝ) : ℂ) * Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I) := by
  rw [localDbar, dbarCoefficient_apply, capModeFn_fderiv_one hu, capModeFn_fderiv_I hu]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **`∂` of a mode**: `∂_ζ (w e^{iνθ}) = ½(w' + νw) e^{iνθ}`. -/
theorem localDz_capModeFn {ν : ℝ} {u : ℝ → ℝ} {d : ℝ} {ζ : ℂ}
    (hu : HasDerivAt u d ζ.re) :
    localDz (capModeFn ν u) ζ =
      (((d + ν * u ζ.re) / 2 : ℝ) : ℂ) * Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I) := by
  rw [localDz, capModeFn_fderiv_one hu, capModeFn_fderiv_I hu]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ### The mode equation of `S + μ` -/

/-- The flux `W = H ∂_ζ̄ g`-coefficient `e^{-φ}(u' - νu)/2` of the mode. -/
def capModeFlux (ν : ℝ) (p u u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-p s) * ((u' s - ν * u s) / 2)

/-- Its derivative. -/
def capModeFluxD (ν : ℝ) (p p' u' u'' : ℝ → ℝ) (u : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-p s) * (-(p' s) * ((u' s - ν * u s) / 2) + (u'' s - ν * u' s) / 2)

theorem capModeFlux_hasDerivAt {ν s : ℝ} {p p' u u' u'' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u' (u'' s) s) :
    HasDerivAt (capModeFlux ν p u u') (capModeFluxD ν p p' u' u'' u s) s := by
  have h := (hp.neg.exp).mul (((hu'.sub (hu.const_mul ν)).div_const 2))
  unfold capModeFlux capModeFluxD
  convert h using 1
  simp only [Pi.neg_apply, Pi.sub_apply]
  ring

/-- **Separation of variables for `S + μ`.** For `S g = -(AH)⁻¹ ∂_ζ (H ∂_ζ̄ g)` with
`A = e^{2φ}`, `H = e^{-φ}` (so `AH = e^{φ}`), on the mode `g = u e^{iνθ}`:
`(S + μ) g = [-e^{-φ}(W' + νW)/2 + μu] e^{iνθ}`, `W = e^{-φ}(u' - νu)/2`. -/
theorem capMode_separation {ν μ : ℝ} {p p' u u' u'' : ℝ → ℝ}
    (hp : ∀ s, HasDerivAt p (p' s) s) (hu : ∀ s, HasDerivAt u (u' s) s)
    (hu' : ∀ s, HasDerivAt u' (u'' s) s) (ζ : ℂ) :
    -((Real.exp (p ζ.re) : ℂ))⁻¹ *
        localDz (fun w => (Real.exp (-p w.re) : ℂ) * localDbar (capModeFn ν u) w) ζ +
      (μ : ℂ) * capModeFn ν u ζ =
      ((-Real.exp (-p ζ.re) * (capModeFluxD ν p p' u' u'' u ζ.re +
          ν * capModeFlux ν p u u' ζ.re) / 2 + μ * u ζ.re : ℝ) : ℂ) *
        Complex.exp (((ν * ζ.im : ℝ) : ℂ) * Complex.I) := by
  have hfun : (fun w => (Real.exp (-p w.re) : ℂ) * localDbar (capModeFn ν u) w) =
      capModeFn ν (capModeFlux ν p u u') := by
    funext w
    rw [localDbar_capModeFn (hu w.re), capModeFn, capModeFlux]
    push_cast
    ring
  rw [hfun, localDz_capModeFn (capModeFlux_hasDerivAt (hp ζ.re) (hu ζ.re) (hu' ζ.re)),
    capModeFn]
  have he : Real.exp (-p ζ.re) = (Real.exp (p ζ.re))⁻¹ := Real.exp_neg _
  rw [he]
  push_cast
  ring

/-- **The mode equation.** `(S + μ) g = 0` in mode `ν` iff
`u'' = φ' u' + (ν² - νφ' + 4μ e^{2φ}) u`. -/
theorem capMode_equation_iff {ν μ s : ℝ} {p p' u u' u'' : ℝ → ℝ} :
    -Real.exp (-p s) * (capModeFluxD ν p p' u' u'' u s + ν * capModeFlux ν p u u' s) / 2 +
        μ * u s = 0 ↔
      u'' s = p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s := by
  have hE : Real.exp (-p s) * Real.exp (-p s) * Real.exp (2 * p s) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; simp [show -p s + -p s + 2 * p s = 0 by ring]
  have hpos : 0 < Real.exp (-p s) * Real.exp (-p s) := by positivity
  unfold capModeFluxD capModeFlux
  constructor
  · intro h
    have h' : Real.exp (-p s) * Real.exp (-p s) *
        (u'' s - (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s)) = 0 := by
      linear_combination (-4) * h - 4 * μ * u s * hE
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hpos.ne'
    · linarith
  · intro h
    rw [h]
    linear_combination (-(μ * u s)) * hE

/-! ### Conjugation to `v'' = V_ν v` -/

/-- **The cap mode potential** `V_ν = (ν - φ'/2)² - φ''/2 + 4μ e^{2φ}`. -/
def capModePotential (ν μ : ℝ) (p p' p'' : ℝ → ℝ) (s : ℝ) : ℝ :=
  (ν - p' s / 2) ^ 2 - p'' s / 2 + 4 * μ * Real.exp (2 * p s)

/-- `V_ν = w² + w' + 4μe^{2φ}` with `w = ν - φ'/2`, `w' = -φ''/2` (factorized/Riccati form). -/
theorem capModePotential_eq_riccati (ν μ : ℝ) (p p' p'' : ℝ → ℝ) (s : ℝ) :
    capModePotential ν μ p p' p'' s =
      (ν - p' s / 2) ^ 2 + (-(p'' s / 2)) + 4 * μ * Real.exp (2 * p s) := by
  unfold capModePotential; ring

/-- **`V_ν ≥ 0`** for every real `ν`, from `φ'' ≤ 0` (`K ≥ 0`) and `μ ≥ 0`. -/
theorem capModePotential_nonneg {ν μ s : ℝ} {p p' p'' : ℝ → ℝ} (hμ : 0 ≤ μ)
    (h : p'' s ≤ 0) : 0 ≤ capModePotential ν μ p p' p'' s := by
  unfold capModePotential
  have := Real.exp_pos (2 * p s)
  nlinarith [sq_nonneg (ν - p' s / 2), mul_nonneg hμ this.le]

/-- The conjugated (unitary) coefficient `v = e^{-φ/2} u`. -/
def capConj (p u : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (-(p s / 2)) * u s

/-- Its derivative `v' = e^{-φ/2}(u' - φ' u/2)`. -/
def capConjD (p p' u u' : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-(p s / 2)) * (u' s - p' s * u s / 2)

theorem capConj_hasDerivAt {s : ℝ} {p p' u u' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hu : HasDerivAt u (u' s) s) :
    HasDerivAt (capConj p u) (capConjD p p' u u' s) s := by
  have h := ((hp.div_const 2).neg.exp).mul hu
  unfold capConj capConjD
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- **Conjugation.** If `u'' = φ'u' + (ν² - νφ' + 4μe^{2φ})u`, then `v = e^{-φ/2}u` satisfies
`v'' = V_ν v`. -/
theorem capConjD_hasDerivAt {ν μ s : ℝ} {p p' p'' u u' : ℝ → ℝ}
    (hp : HasDerivAt p (p' s) s) (hp' : HasDerivAt p' (p'' s) s)
    (hu : HasDerivAt u (u' s) s)
    (hu' : HasDerivAt u'
      (p' s * u' s + (ν ^ 2 - ν * p' s + 4 * μ * Real.exp (2 * p s)) * u s) s) :
    HasDerivAt (capConjD p p' u u')
      (capModePotential ν μ p p' p'' s * capConj p u s) s := by
  have h := ((hp.div_const 2).neg.exp).mul (hu'.sub ((hp'.mul hu).div_const 2))
  unfold capConjD capModePotential capConj
  convert h using 1
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.mul_apply]
  ring

/-- **Form version.** `H|∂_ζ̄ g|² = e^{-φ}((u' - νu)/2)² = ¼(v' - (ν - φ'/2)v)²`. -/
theorem capMode_energy_density (ν : ℝ) (p p' u u' : ℝ → ℝ) (s : ℝ) :
    Real.exp (-p s) * ((u' s - ν * u s) / 2) ^ 2 =
      (capConjD p p' u u' s - (ν - p' s / 2) * capConj p u s) ^ 2 / 4 := by
  have he : Real.exp (-p s) = Real.exp (-(p s / 2)) * Real.exp (-(p s / 2)) := by
    rw [← Real.exp_add]; ring_nf
  unfold capConjD capConj
  rw [he]
  ring

/-! ### The Robin coefficient of the actual cap -/

/-- **`b_ν ≥ 0` for the convex cap.** Let `u` solve the NS mode equation of `S + μ` (`μ ≥ 0`, any
real `ν`) on the cap `s ≤ S` of `capProfile' δ`, written in `s = log|z|`, with the tip condition
`v v' → 0` (`v = e^{-φ/2}u`) as `s → -∞`. If `S` lies on the flat cylinder (`e^{2S} ≥ 2δ²`) and
`u S ≠ 0`, then `b_ν = u'(S)/u(S) ≥ 0`; in the convention of `capDtN` (`t = -s`,
`ũ(t) = u(-t)`), `ũ'(-S) = -b_ν ũ(-S)`. -/
theorem capLichnerowicz_robin_nonneg {δ : ℝ} (hδ : 0 < δ) {ν μ S : ℝ} (hμ : 0 ≤ μ)
    {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Iic S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S, HasDerivAt u'
      (capPhiD δ s * u' s +
        (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s) s)
    (htip : Tendsto (fun s => capConj (capPhi δ) u s *
      capConjD (capPhi δ) (capPhiD δ) u u' s) atBot (𝓝 0))
    (hcyl : 2 ≤ capTau δ S) (hS : u S ≠ 0) :
    0 ≤ u' S / u S ∧ -u' S = -(u' S / u S) * u S := by
  set v := capConj (capPhi δ) u
  set v' := capConjD (capPhi δ) (capPhiD δ) u u'
  set V := capModePotential ν μ (capPhi δ) (capPhiD δ) (capPhiDD δ)
  have hv : ∀ s ∈ Iic S, HasDerivAt v (v' s) s := fun s hs =>
    capConj_hasDerivAt (capPhi_hasDerivAt hδ s) (hu s hs)
  have hv' : ∀ s ∈ Iic S, HasDerivAt v' (V s * v s) s := fun s hs =>
    capConjD_hasDerivAt (capPhi_hasDerivAt hδ s) (capPhiD_hasDerivAt hδ s) (hu s hs) (hu' s hs)
  have hvS : v S = u S := by simp [v, capConj, capPhi_cyl hδ hcyl]
  have hv'S : v' S = u' S := by simp [v', capConjD, capPhi_cyl hδ hcyl, capPhiD_cyl hcyl]
  -- reflect `t = -s`, tip at `+∞`
  have hU : ∀ t ∈ Ici (-S), HasDerivAt (fun t => v (-t)) (-v' (-t)) t := by
    intro t ht
    have h := (hv (-t) (by simp at ht ⊢; linarith)).comp t (hasDerivAt_neg t)
    simpa using h
  have hU' : ∀ t ∈ Ici (-S), HasDerivAt (fun t => -v' (-t)) (V (-t) * v (-t)) t := by
    intro t ht
    have h := ((hv' (-t) (by simp at ht ⊢; linarith)).comp t (hasDerivAt_neg t)).neg
    simpa using h
  have hV : ∀ t ∈ Ici (-S), 0 ≤ V (-t) := fun t _ =>
    capModePotential_nonneg hμ (capPhiDD_nonpos hδ _)
  have htip' : Tendsto (fun t => v (-t) * -v' (-t)) atTop (𝓝 0) := by
    have := (htip.comp tendsto_neg_atTop_atBot).neg
    simpa [Function.comp_def] using this
  have hS' : v (-(-S)) ≠ 0 := by simpa [hvS] using hS
  obtain ⟨h1, -⟩ := capRobin_nonneg_of_potential hU hU' hV htip' hS'
  simp only [neg_neg, hvS, hv'S] at h1
  exact ⟨h1, by field_simp⟩

/-- **The tip condition from regularity at `z = 0`.** If near the tip `u(s) = e^{s/2} F(e^s)`,
`u'(s) = e^{s/2}(F(e^s)/2 + e^s F'(e^s))` with `F`, `F'` bounded (the angular mode of the
coefficient of a section `f (dz)^{1/2}` that is `C¹` at `z = 0`), then `v v' → 0`. -/
theorem capTip_of_regular {δ : ℝ} (hδ : 0 < δ) {u u' F F' : ℝ → ℝ} {S₀ M : ℝ}
    (hrep : ∀ s ≤ S₀, u s = Real.exp (s / 2) * F (Real.exp s) ∧
      u' s = Real.exp (s / 2) * (F (Real.exp s) / 2 + Real.exp s * F' (Real.exp s)))
    (hbd : ∀ s ≤ S₀, |F (Real.exp s)| ≤ M ∧ |F' (Real.exp s)| ≤ M) :
    Tendsto (fun s => capConj (capPhi δ) u s *
      capConjD (capPhi δ) (capPhiD δ) u u' s) atBot (𝓝 0) := by
  set B := δ * Real.exp ((Real.log 2 - capConst) / 2)
  have hB : 0 ≤ B := by positivity
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hbd S₀ le_rfl).1
  have hτ1 : ∀ᶠ s in atBot, capTau δ s ≤ 1 :=
    (capTau_tendsto_atBot δ).eventually (Iic_mem_nhds (by norm_num))
  have hlim : Tendsto (fun s => B * M ^ 2 * (capTau δ s + Real.exp s)) atBot (𝓝 0) := by
    have := ((capTau_tendsto_atBot δ).add Real.tendsto_exp_atBot).const_mul (B * M ^ 2)
    simpa using this
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hτ1, eventually_le_atBot S₀] with s hs hs0
  obtain ⟨hu, hu'⟩ := hrep s hs0
  obtain ⟨hF, hF'⟩ := hbd s hs0
  have hτ := capTau_pos hδ s
  have hD := capPhiD_cap hδ hs
  have hE : Real.exp (-(capPhi δ s / 2)) * Real.exp (s / 2) *
      (Real.exp (-(capPhi δ s / 2)) * Real.exp (s / 2)) = Real.exp (s - capPhi δ s) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hid : capConj (capPhi δ) u s * capConjD (capPhi δ) (capPhiD δ) u u' s =
      Real.exp (s - capPhi δ s) * (F (Real.exp s) ^ 2 * (capTau δ s / (capTau δ s + 1)) / 2 +
        Real.exp s * (F (Real.exp s) * F' (Real.exp s))) := by
    rw [← hE, capConj, capConjD, hu, hu', hD]
    field_simp
    ring
  rw [hid, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hEle := exp_sub_capPhi_le hδ hs
  have hq : 0 ≤ capTau δ s / (capTau δ s + 1) := by positivity
  have hq1 : capTau δ s / (capTau δ s + 1) ≤ capTau δ s := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hF2 : F (Real.exp s) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hF 2
  have hFF : |F (Real.exp s) * F' (Real.exp s)| ≤ M ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hF hF' (abs_nonneg _) hM
  have hin : |F (Real.exp s) ^ 2 * (capTau δ s / (capTau δ s + 1)) / 2 +
      Real.exp s * (F (Real.exp s) * F' (Real.exp s))| ≤ M ^ 2 * (capTau δ s + Real.exp s) := by
    have hes := Real.exp_pos s
    have ha : |F (Real.exp s) ^ 2 * (capTau δ s / (capTau δ s + 1)) / 2| ≤ M ^ 2 * capTau δ s := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (F (Real.exp s))]
    have hb : |Real.exp s * (F (Real.exp s) * F' (Real.exp s))| ≤ M ^ 2 * Real.exp s := by
      rw [abs_mul, abs_of_pos hes]; nlinarith
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ha hb
      _ = _ := by ring
  calc Real.exp (s - capPhi δ s) * |_| ≤ B * (M ^ 2 * (capTau δ s + Real.exp s)) :=
        mul_le_mul hEle hin (abs_nonneg _) hB
    _ = _ := by ring

/-! ### Discharging the cap hypothesis of the NS cylinder blocks -/

/-- `abs_capDtN_sub_le` for the convex cap: the Robin coefficient `b_ν = u'(S)/u(S)` of a cap
mode solution is admissible. -/
theorem capLichnerowicz_abs_capDtN_sub_le {δ : ℝ} (hδ : 0 < δ) {ν μ S κ T : ℝ} (hμ : 0 ≤ μ)
    {u u' : ℝ → ℝ}
    (hu : ∀ s ∈ Iic S, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Iic S, HasDerivAt u'
      (capPhiD δ s * u' s +
        (ν ^ 2 - ν * capPhiD δ s + 4 * μ * Real.exp (2 * capPhi δ s)) * u s) s)
    (htip : Tendsto (fun s => capConj (capPhi δ) u s *
      capConjD (capPhi δ) (capPhiD δ) u u' s) atBot (𝓝 0))
    (hcyl : 2 ≤ capTau δ S) (hS : u S ≠ 0) (hκ : 0 < κ) (hT : 1 / 2 ≤ κ * T) :
    |capDtN κ T (u' S / u S) - κ| ≤ 4 * κ * Real.exp (-2 * κ * T) :=
  abs_capDtN_sub_le hκ hT (capLichnerowicz_robin_nonneg hδ hμ hu hu' htip hcyl hS).1

/-- `nsCap_sum_le` for the convex cap: for every NS mode `ν + ½` (`ν : ℤ`) let `u ν` solve the
cap mode equation at `μ = λ/4` (so that `κ_ν = nsKappa ν λ` on the flat part) with the tip
condition and `u ν S ≠ 0`; then the summed cap error is `≤ 16 e^{-L/2}`. -/
theorem capLichnerowicz_nsCap_sum_le {δ : ℝ} (hδ : 0 < δ) {S L lam : ℝ} (hL : 2 ≤ L)
    (hlam : 0 ≤ lam) (u u' : ℤ → ℝ → ℝ)
    (hu : ∀ ν, ∀ s ∈ Iic S, HasDerivAt (u ν) (u' ν s) s)
    (hu' : ∀ ν : ℤ, ∀ s ∈ Iic S, HasDerivAt (u' ν)
      (capPhiD δ s * u' ν s + (((ν : ℝ) + 1 / 2) ^ 2 - ((ν : ℝ) + 1 / 2) * capPhiD δ s +
        4 * (lam / 4) * Real.exp (2 * capPhi δ s)) * u ν s) s)
    (htip : ∀ ν, Tendsto (fun s => capConj (capPhi δ) (u ν) s *
      capConjD (capPhi δ) (capPhiD δ) (u ν) (u' ν) s) atBot (𝓝 0))
    (hcyl : 2 ≤ capTau δ S) (hS : ∀ ν, u ν S ≠ 0) :
    Summable (fun ν => |capDtN (nsKappa ν lam) (L / 2) (u' ν S / u ν S) - nsKappa ν lam|) ∧
      ∑' ν, |capDtN (nsKappa ν lam) (L / 2) (u' ν S / u ν S) - nsKappa ν lam| ≤
        16 * Real.exp (-(L / 2)) :=
  nsCap_sum_le hL hlam (fun ν => u' ν S / u ν S) fun ν =>
    (capLichnerowicz_robin_nonneg hδ (by positivity) (hu ν) (hu' ν) (htip ν) hcyl (hS ν)).1

end ArithCoh.Jorgenson.Gluing
