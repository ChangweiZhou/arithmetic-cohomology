module

public import RequestProject.Jorgenson.ForwardZetaPrimeNegOneAnchor

/-!
# Jorgenson §§5–6: the genus-zero constant a(0)

Jorgenson ("Degenerating hyperbolic Riemann surfaces and an evaluation of
the constant in Deligne's arithmetic Riemann-Roch theorem", 2019 version)
defines (Definition 1.3, (5.1))

  a(0)/4 = log det Δ_{S,ρ^{1/2}} + (1/2) c_{Δ,ρ}(P¹),    c_{Δ,µ} = log(det*Δ_O / vol_µ),

with Δ the d-Laplacian. This module evaluates it from the actual spectra of
the anti-hyperbolic (round, area 4π) metric µ_ah:

* Δ_O: eigenvalues n(n+1), multiplicity 2n+1 (ForwardSphereZetaContinuationCore);
* Δ_S, S = O(-1): the d-Laplacian 2∂̄*∂̄ on S is D² on one chirality, so its
  eigenvalues are (k+1)² with multiplicity 2(k+1), half of the D² spectrum
  of ForwardSphereSpinZetaCore. Hence ζ_S(s) = 2ζ(2s-1).

For µ_d = e^d µ_ah every eigenvalue is multiplied by e^{-d}, so
ζ_{µ_d}(s) = e^{sd} ζ_{µ_ah}(s) and log det_{µ_d} = log det_{µ_ah} - d ζ(0)
(Lemma 6.2). The canonical and Arakelov metrics are µ_ca = µ_ah/(4π),
µ_Ar = (e/4) µ_ah. The module proves:

* Proposition 6.1: 6 log det*Δ_{O,ah} = -24ζ'(-1) + 3;
* Lemma 6.2 and (6.3) at g = 0: -6 ζ_O(0) = 4;
* the determinants and structure constants for µ_ah, µ_ca, µ_Ar (§6);
* Theorem 5.1: log det Δ_{S,Ar} = c_{Δ,Ar}(P¹) + log 2π (spectrally);
* metric independence of Definition 1.3;
* Theorem 6.3: a(0) = 6 c_{Δ,Ar}(P¹) + 4 log 2π = -24ζ'(-1) + 1 - 2 log 2 - 2 log 2π,
  which is `jorgensonA0`, and the Additional Remark a(0) = 6 c_{Δ^c,Ar}(P¹).

Correction to the printed text: the paper's line
"6 log det*Δ_{O,ca} = -24ζ'(-1) + 1 - 4 log 2 - 4 log 2π" contradicts its own
value of 6c_{Δ,ca}; Proposition 6.1 and Lemma 6.2 give the constant 3, which is
what is proved here. No other value is affected.

Spectral input status: the two spectra are the classical spherical-harmonic
(resp. spinor-harmonic) enumerations; their identification with the
geometric operators on P¹ is tracked separately.
-/

@[expose] public noncomputable section

open Complex Real

namespace ArithCoh.Jorgenson.ForwardSphere

/-! ### The spinor zeta ζ_S = half of the D² zeta -/

/-- Spinor (S = O(-1)) mode 2(k+1)((k+1)²)^{-s}: half of the D² mode. -/
def sphereSpinorModeTerm (s : ℂ) (k : ℕ) : ℂ := sphereDiracModeTerm s k / 2

/-- Continued ζ_S(s) = 2ζ(2s-1). -/
def sphereSpinorZeta (s : ℂ) : ℂ := sphereDiracZetaContinued s / 2

theorem sphereSpinor_hasSum (s : ℂ) (hs : 1 < s.re) :
    HasSum (sphereSpinorModeTerm s) (sphereSpinorZeta s) :=
  (sphereDirac_hasSum s hs).div_const 2

theorem sphereSpinorModeTerm_multiplicity (s : ℂ) (k : ℕ) :
    sphereSpinorModeTerm s k =
      (2 * ((k : ℂ) + 1)) * Complex.exp (-s * (Real.log (sphereDiracSqEigenvalue k) : ℂ)) := by
  unfold sphereSpinorModeTerm sphereDiracModeTerm sphereDiracSqMultiplicity
  push_cast
  ring

theorem sphereSpinorZeta_zero : sphereSpinorZeta 0 = -1 / 6 := by
  unfold sphereSpinorZeta
  rw [sphereDiracZetaContinued_zero]
  norm_num

theorem sphereSpinorZeta_hasDerivAt_zero :
    HasDerivAt sphereSpinorZeta (4 * deriv riemannZeta (-1)) 0 := by
  have h := sphereDiracZetaContinued_hasDerivAt_zero.div_const 2
  convert h using 1
  ring

/-! ### Metric scaling µ_d = e^d µ_ah (Lemma 6.2) -/

/-- Zeta of the operator for the metric e^d µ: every eigenvalue is
multiplied by e^{-d}, so ζ_d(s) = e^{sd} ζ(s). -/
def metricScaledZeta (d : ℝ) (ζ : ℂ → ℂ) (s : ℂ) : ℂ := Complex.exp (s * d) * ζ s

/-- The rescaled Dirichlet terms are literally the terms of the rescaled
spectrum: (e^{-d}λ)^{-s} = e^{sd} λ^{-s} for λ > 0. -/
theorem rescaled_mode_eq (d : ℝ) (lam : ℝ) (hlam : 0 < lam) (s : ℂ) :
    Complex.exp (-s * (Real.log (Real.exp (-d) * lam) : ℂ)) =
      Complex.exp (s * d) * Complex.exp (-s * (Real.log lam : ℂ)) := by
  rw [Real.log_mul (Real.exp_pos _).ne' hlam.ne', Real.log_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem metricScaledZeta_hasDerivAt (d : ℝ) {ζ : ℂ → ℂ} {ζ' : ℂ} (h : HasDerivAt ζ ζ' 0) :
    HasDerivAt (metricScaledZeta d ζ) ((d : ℂ) * ζ 0 + ζ') 0 := by
  have he : HasDerivAt (fun s : ℂ => Complex.exp (s * d)) (d : ℂ) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).mul_const (d : ℂ)).cexp
    simpa using this
  have hp := he.mul h
  unfold metricScaledZeta
  convert hp using 1
  simp

/-- log ‖det‖ for the metric e^d µ: log det_0 - d ζ(0) (real parts). -/
theorem log_norm_det_metricScaled (d : ℝ) {ζ : ℂ → ℂ} {ζ' : ℂ} (h : HasDerivAt ζ ζ' 0) :
    Real.log ‖Complex.exp (-deriv (metricScaledZeta d ζ) 0)‖ =
      -ζ'.re - d * (ζ 0).re := by
  rw [(metricScaledZeta_hasDerivAt d h).deriv, Complex.norm_exp, Real.log_exp]
  simp [Complex.add_re, Complex.mul_re]
  ring

/-! ### The genus-zero determinants as functions of the scaling exponent d -/

/-- log det*Δ_O for the metric e^d µ_ah. -/
def logDetO (d : ℝ) : ℝ :=
  Real.log ‖Complex.exp (-deriv (metricScaledZeta d sphereZetaContinued) 0)‖

/-- log det Δ_S for the metric e^d µ_ah. -/
def logDetS (d : ℝ) : ℝ :=
  Real.log ‖Complex.exp (-deriv (metricScaledZeta d sphereSpinorZeta) 0)‖

/-- vol(P¹) for the metric e^d µ_ah. -/
def volP1 (d : ℝ) : ℝ := 4 * π * Real.exp d

/-- The structure constant c_{Δ,µ}(P¹) = log(det*Δ_O / vol). -/
def structureConstP1 (d : ℝ) : ℝ := logDetO d - Real.log (volP1 d)

theorem logDetO_eq (d : ℝ) : logDetO d = 1 / 2 - 4 * zetaPrimeNegOne + 2 / 3 * d := by
  unfold logDetO
  rw [log_norm_det_metricScaled d sphereZetaContinued_hasDerivAt_zero, sphereZetaContinued_zero,
    zetaPrimeNegOne]
  simp [Complex.sub_re, Complex.mul_re]
  norm_num
  ring

theorem logDetS_eq (d : ℝ) : logDetS d = -4 * zetaPrimeNegOne + d / 6 := by
  unfold logDetS
  rw [log_norm_det_metricScaled d sphereSpinorZeta_hasDerivAt_zero, sphereSpinorZeta_zero,
    zetaPrimeNegOne]
  simp [Complex.mul_re]
  norm_num
  ring

theorem log_volP1 (d : ℝ) : Real.log (volP1 d) = Real.log 2 + Real.log (2 * π) + d := by
  unfold volP1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    show (4 : ℝ) * π = 2 * (2 * π) by ring, Real.log_mul (by norm_num) (by positivity)]

/-- (6.3) at g = 0: -6 ζ_O(0) = 4 + 2g = 4. -/
theorem zetaO_zero_genus_zero : -6 * sphereZetaContinued 0 = 4 := by
  rw [sphereZetaContinued_zero]; norm_num

/-- Lemma 6.2. -/
theorem lemma_6_2 (d₀ d : ℝ) :
    6 * logDetO (d₀ + d) - 6 * logDetO d₀ = 4 * d ∧
    Real.log (volP1 (d₀ + d)) - Real.log (volP1 d₀) = d ∧
    6 * structureConstP1 (d₀ + d) - 6 * structureConstP1 d₀ = -2 * d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [logDetO_eq, logDetO_eq]; ring
  · rw [log_volP1, log_volP1]; ring
  · unfold structureConstP1; rw [logDetO_eq, logDetO_eq, log_volP1, log_volP1]; ring

/-- Proposition 6.1 (Vardi): 6 log det*Δ_{O,ah} = -24ζ'(-1) + 3. -/
theorem proposition_6_1 : 6 * logDetO 0 = -24 * zetaPrimeNegOne + 3 := by
  rw [logDetO_eq]; ring

/-- The three metrics: ah (d = 0), ca (d = -log 4π), Ar (d = 1 - 2 log 2, µ_Ar = (e/4)µ_ah). -/
def dAh : ℝ := 0
def dCa : ℝ := -Real.log (4 * π)
def dAr : ℝ := 1 - 2 * Real.log 2

theorem log_four_pi : Real.log (4 * π) = Real.log 2 + Real.log (2 * π) := by
  rw [show (4 : ℝ) * π = 2 * (2 * π) by ring, Real.log_mul (by norm_num) (by positivity)]

theorem dAr_metric : Real.exp dAr = Real.exp 1 / 4 := by
  unfold dAr
  rw [Real.exp_sub, show 2 * Real.log 2 = Real.log 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num, Real.exp_log (by norm_num)]

theorem dCa_metric : Real.exp dCa = 1 / (4 * π) := by
  unfold dCa
  rw [Real.exp_neg, Real.exp_log (by positivity), one_div]

/-- (6.4): the volumes. -/
theorem volumes_6_4 :
    Real.log (volP1 dAh) = Real.log 2 + Real.log (2 * π) ∧
    Real.log (volP1 dCa) = 0 ∧
    Real.log (volP1 dAr) = 1 + Real.log (2 * π) - Real.log 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [log_volP1, dAh]; ring
  · rw [log_volP1, dCa, log_four_pi]; ring
  · rw [log_volP1, dAr]; ring

/-- The §6 determinant values (with the corrected constant 3 for µ_ca). -/
theorem determinants_section_6 :
    6 * logDetO dAh = -24 * zetaPrimeNegOne + 3 ∧
    6 * logDetO dCa = -24 * zetaPrimeNegOne + 3 - 4 * Real.log 2 - 4 * Real.log (2 * π) ∧
    6 * logDetO dAr = -24 * zetaPrimeNegOne + 7 - 8 * Real.log 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [logDetO_eq, dAh]; ring
  · rw [logDetO_eq, dCa, log_four_pi]; ring
  · rw [logDetO_eq, dAr]; ring

/-- The §6 structure constants (the paper lists 6c). -/
theorem structureConstants_section_6 :
    6 * structureConstP1 dAh =
      -24 * zetaPrimeNegOne + 3 - 6 * Real.log 2 - 6 * Real.log (2 * π) ∧
    6 * structureConstP1 dCa =
      -24 * zetaPrimeNegOne + 3 - 4 * Real.log 2 - 4 * Real.log (2 * π) ∧
    6 * structureConstP1 dAr =
      -24 * zetaPrimeNegOne + 1 - 2 * Real.log 2 - 6 * Real.log (2 * π) := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold structureConstP1 <;>
    rw [logDetO_eq, log_volP1] <;> simp only [dAh, dCa, dAr, log_four_pi] <;> ring

/-- Theorem 5.1: log det Δ_{S,Ar} = c_{Δ,Ar}(P¹) + log 2π. -/
theorem theorem_5_1 : logDetS dAr = structureConstP1 dAr + Real.log (2 * π) := by
  unfold structureConstP1
  rw [logDetS_eq, logDetO_eq, log_volP1, dAr]
  ring

/-- Definition 1.3: a(0) := 4 (log det Δ_S + c_Δ/2), for the metric e^d µ_ah. -/
def deligneA0Jorgenson (d : ℝ) : ℝ := 4 * (logDetS d + structureConstP1 d / 2)

/-- Definition 1.3 is independent of the metric (Proposition 1.1, here exact). -/
theorem deligneA0Jorgenson_metric_independent (d d' : ℝ) :
    deligneA0Jorgenson d = deligneA0Jorgenson d' := by
  unfold deligneA0Jorgenson structureConstP1
  rw [logDetS_eq, logDetS_eq, logDetO_eq, logDetO_eq, log_volP1, log_volP1]
  ring

open ArithCoh.Archimedean.Wentworth in
/-- Theorem 6.3. -/
theorem theorem_6_3 (d : ℝ) :
    deligneA0Jorgenson d = 6 * structureConstP1 dAr + 4 * Real.log (2 * π) ∧
    deligneA0Jorgenson d =
      -24 * zetaPrimeNegOne + 1 - 2 * Real.log 2 - 2 * Real.log (2 * π) ∧
    deligneA0Jorgenson d = jorgensonA0 zetaPrimeNegOne := by
  have h : deligneA0Jorgenson d = deligneA0Jorgenson dAr :=
    deligneA0Jorgenson_metric_independent d dAr
  have h1 : deligneA0Jorgenson dAr = 6 * structureConstP1 dAr + 4 * Real.log (2 * π) := by
    unfold deligneA0Jorgenson
    rw [theorem_5_1]; ring
  refine ⟨h.trans h1, ?_, ?_⟩
  · rw [h, h1, structureConstants_section_6.2.2]; ring
  · rw [h, h1, structureConstants_section_6.2.2, jorgensonA0]; ring

/-- The d^c-Laplacian Δ^c = Δ/(2π): det*Δ^c = (2π)^{-ζ_O(0)} det*Δ, i.e.
log det*Δ^c = log det*Δ + (2/3) log 2π. -/
def logDetOc (d : ℝ) : ℝ := logDetO d + 2 / 3 * Real.log (2 * π)

theorem logDetOc_rescaling (d : ℝ) :
    logDetOc d = logDetO d - Real.log (1 / (2 * π)) * (-(sphereZetaContinued 0).re) := by
  unfold logDetOc
  rw [sphereZetaContinued_zero, one_div, Real.log_inv]
  norm_num
  ring

/-- Additional Remark (§6): a(0) = 6 c_{Δ^c,Ar}(P¹). -/
theorem a0_eq_six_cDeltaC_Ar (d : ℝ) :
    deligneA0Jorgenson d = 6 * (logDetOc dAr - Real.log (volP1 dAr)) := by
  rw [(theorem_6_3 d).1]
  unfold logDetOc structureConstP1
  ring

end ArithCoh.Jorgenson.ForwardSphere
