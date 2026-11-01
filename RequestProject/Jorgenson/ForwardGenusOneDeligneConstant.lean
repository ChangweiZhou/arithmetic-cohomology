module

public import RequestProject.Jorgenson.ForwardJacobiThetaNullEta
public import RequestProject.Jorgenson.ForwardSpinCoverThreeTwistedEta
public import RequestProject.Jorgenson.ForwardEllipticArakelovScalarDeterminant

/-!
# J10: the genus-one Deligne constant a(1) = 0

Wentworth's addendum (Definition 3.2) defines Deligne's constant by

  -a(g)/4 = log T(χ⊗Δ) + (1/2) log λ(M) - log ‖ϑ‖²(χ),

for χ with h⁰(χ⊗Δ) = h¹(χ⊗Δ) = 0, where M carries the Arakelov metric,
T is the zeta-regularized Dolbeault determinant, λ(M) = Det*Δ/(A det Im Ω),
and ‖ϑ‖² is Fay's theta norm ‖ϑ‖²(z) = e^{-2π (Im z)²/Im τ} |θ(z,τ)|².

In genus one, with M = ℂ/(ℤ+τℤ) and Riemann divisor Δ = (1+τ)/2, the three
points χ = 1/2, τ/2, 0 give the three nontrivial (even) spin characters
χ⊗Δ = x, y, diagonal. This module proves, for each of them:

* T is independent of every constant rescaling of the operator
  (ζ_spin(0) = 0), so the Arakelov area normalization and the Dolbeault
  factor do not change it; T equals the checked spin determinant;
* T · λ(M)^{1/2} = ‖ϑ‖²(χ), using λ(M) = |η|⁴ (ForwardEllipticArakelov…)
  and the theta-null/eta identities (ForwardJacobiThetaNullEta);
* hence the Definition 3.2 defect vanishes: a(1) = 0.

This is Deligne's Remark 11.5 (Φ = 0 in genus one) in Wentworth's
normalization, consistent with Prop. 3.3: a(1) + c₁ + 8 log 2π = 0.
-/

@[expose] public noncomputable section

open Complex Real

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus ArithCoh.Jorgenson.ForwardJacobi

/-- Fay's theta norm ‖ϑ‖²(z) = e^{-2π (Im z)²/Im τ} |θ(z,τ)|². -/
def fayThetaNormSq (z τ : ℂ) : ℝ :=
  Real.exp (-2 * π * z.im ^ 2 / τ.im) * ‖jacobiTheta₂ z τ‖ ^ 2

/-- The Jacobian point χ with χ ⊗ Δ the given nontrivial spin character
(Δ = (1+τ)/2). -/
def genusOneSpinPoint (τ : ℂ) : SpinDoubleCoverKind → ℂ
  | .x => 1 / 2
  | .y => τ / 2
  | .diagonal => 0

/-- The spin Dolbeault determinant T(χ⊗Δ) (raw spectrum). -/
def genusOneSpinDeterminant (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) : ℂ :=
  originalSpinZetaDeterminant a b hb (spinCoverEpsilon c) (spinCoverDelta c)
    (spinCoverCharacter_nontrivial c)

/-- T is unchanged by any constant rescaling c of the operator, since
ζ_spin(0) = 0: this covers the Arakelov area normalization and the
Dolbeault-versus-Laplace factor. -/
theorem genusOneSpinDeterminant_rescale (a b : ℝ) (hb : 0 < b)
    (c : SpinDoubleCoverKind) (κ : ℝ) (hκ : 0 < κ) :
    originalScalarZetaDeterminant
        (scalarRescaledZeta κ (originalSpinZeta a b hb (spinCoverEpsilon c)
          (spinCoverDelta c) (spinCoverCharacter_nontrivial c))) =
      genusOneSpinDeterminant a b hb c := by
  unfold originalScalarZetaDeterminant genusOneSpinDeterminant originalSpinZetaDeterminant
  rw [scalarRescaledZeta_deriv_zero κ hκ _
    (originalSpinZeta_differentiableAt_zero a b hb _ _ _),
    originalSpinZeta_zero]
  simp

/-- Genus-one Definition 3.2 defect: a := -4(log T + ½ log λ - log ‖ϑ‖²). -/
def genusOneDeligneDefect (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) : ℝ :=
  -4 * (Real.log (genusOneSpinDeterminant a b hb c).re +
    (1 / 2) * Real.log (genusOneFaltingsLambda a b hb).re -
    Real.log (fayThetaNormSq (genusOneSpinPoint (originalEllipticTau a b) c)
      (originalEllipticTau a b)))

theorem tau_half (a b : ℝ) :
    originalEllipticTau (a / 2) (b / 2) = originalEllipticTau a b / 2 := by
  unfold originalEllipticTau; push_cast; ring

theorem tau_double (a b : ℝ) :
    originalEllipticTau (2 * a) (2 * b) = 2 * originalEllipticTau a b := by
  unfold originalEllipticTau; push_cast; ring

theorem tau_half_shift (a b : ℝ) :
    originalEllipticTau ((a + 1) / 2) (b / 2) = (originalEllipticTau a b + 1) / 2 := by
  unfold originalEllipticTau; push_cast; ring

theorem tau_im (a b : ℝ) : (originalEllipticTau a b).im = b := by
  simp [originalEllipticTau]

theorem eta_norm_pos {w : ℂ} (hw : 0 < w.im) : 0 < ‖ModularForm.eta w‖ :=
  norm_pos_iff.mpr (ModularForm.eta_ne_zero hw)

/-- The key identity T · λ^{1/2} = ‖ϑ‖²(χ). -/
theorem genusOne_T_sqrtLambda_eq_theta (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    (genusOneSpinDeterminant a b hb c).re * Real.sqrt (genusOneFaltingsLambda a b hb).re =
      fayThetaNormSq (genusOneSpinPoint (originalEllipticTau a b) c)
        (originalEllipticTau a b) := by
  set τ := originalEllipticTau a b with hτdef
  have hτ : 0 < τ.im := by rw [hτdef, tau_im]; exact hb
  set E := ‖ModularForm.eta τ‖ with hE
  have hE0 : 0 < E := eta_norm_pos hτ
  have hlam : (genusOneFaltingsLambda a b hb).re = E ^ 4 := by
    rw [genusOneFaltingsLambda_eq, Complex.ofReal_re]
  have hsq : Real.sqrt (E ^ 4) = E ^ 2 := by
    rw [show E ^ 4 = (E ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [hlam, hsq]
  obtain ⟨hx, hy, hd⟩ := originalThreeSpinFourierDeterminants_eq_eta a b hb
  cases c with
  | x =>
      have hT : (genusOneSpinDeterminant a b hb .x).re =
          ‖ModularForm.eta (τ / 2)‖ ^ 4 / E ^ 4 := by
        unfold genusOneSpinDeterminant
        rw [hx, Complex.ofReal_re, tau_half]
      have hθ := norm_theta01 hτ
      rw [hT]
      unfold fayThetaNormSq genusOneSpinPoint
      have h0 : ((1 : ℂ) / 2).im = 0 := by simp
      rw [h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div, Real.exp_zero, one_mul]
      have hθ' : ‖jacobiTheta₂ (1 / 2) τ‖ = ‖ModularForm.eta (τ / 2)‖ ^ 2 / E := by
        rw [eq_div_iff hE0.ne', hθ]
      rw [hθ']
      field_simp
  | y =>
      have hT : (genusOneSpinDeterminant a b hb .y).re =
          4 * ‖ModularForm.eta (2 * τ)‖ ^ 4 / E ^ 4 := by
        unfold genusOneSpinDeterminant
        rw [hy, Complex.ofReal_re, tau_double]
      have hθ := norm_theta10 hτ
      rw [hT]
      unfold fayThetaNormSq genusOneSpinPoint
      have hphase : ‖cexp (π * I * τ / 4)‖ = Real.exp (-π * b / 4) := by
        rw [Complex.norm_exp]
        congr 1
        have : (π * I * τ / 4).re = -π * τ.im / 4 := by
          simp [Complex.mul_re, Complex.mul_im, Complex.div_re]
        rw [this, hτdef, tau_im]
      have hzim : (τ / 2).im = b / 2 := by
        rw [Complex.div_im]; simp [hτdef, tau_im]; ring
      rw [hzim, hτdef, tau_im, ← hτdef]
      rw [norm_mul, hphase] at hθ
      have hθ' : ‖jacobiTheta₂ (τ / 2) τ‖ =
          2 * ‖ModularForm.eta (2 * τ)‖ ^ 2 / (E * Real.exp (-π * b / 4)) := by
        rw [eq_div_iff (by positivity)]
        rw [← hθ]; ring
      rw [hθ']
      have hexp : Real.exp (-2 * π * (b / 2) ^ 2 / b) =
          Real.exp (-π * b / 4) * Real.exp (-π * b / 4) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      rw [hexp]
      have hpos : 0 < Real.exp (-π * b / 4) := Real.exp_pos _
      field_simp
      ring
  | diagonal =>
      have hT : (genusOneSpinDeterminant a b hb .diagonal).re =
          ‖ModularForm.eta ((τ + 1) / 2)‖ ^ 4 / E ^ 4 := by
        unfold genusOneSpinDeterminant
        rw [hd, Complex.ofReal_re, tau_half_shift]
      have hθ := norm_theta00 hτ
      rw [hT]
      unfold fayThetaNormSq genusOneSpinPoint
      simp only [Complex.zero_im, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_div, Real.exp_zero, one_mul]
      have hθ' : ‖jacobiTheta₂ 0 τ‖ = ‖ModularForm.eta ((τ + 1) / 2)‖ ^ 2 / E := by
        rw [eq_div_iff hE0.ne', hθ]
      rw [hθ']
      field_simp

/-- MAIN J10: Wentworth's Definition 3.2 gives a(1) = 0 for every
nontrivial genus-one spin character. -/
theorem genusOneDeligneDefect_eq_zero (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    genusOneDeligneDefect a b hb c = 0 := by
  set τ := originalEllipticTau a b with hτdef
  have hτ : 0 < τ.im := by rw [hτdef, tau_im]; exact hb
  have hE0 : 0 < ‖ModularForm.eta τ‖ := eta_norm_pos hτ
  have hlam : (genusOneFaltingsLambda a b hb).re = ‖ModularForm.eta τ‖ ^ 4 := by
    rw [genusOneFaltingsLambda_eq, Complex.ofReal_re]
  have hlampos : 0 < (genusOneFaltingsLambda a b hb).re := by rw [hlam]; positivity
  have hkey := genusOne_T_sqrtLambda_eq_theta a b hb c
  have hTpos : 0 < (genusOneSpinDeterminant a b hb c).re := by
    obtain ⟨hx, hy, hd⟩ := originalThreeSpinFourierDeterminants_eq_eta a b hb
    have hp : ∀ w : ℂ, 0 < w.im → 0 < ‖ModularForm.eta w‖ := fun w hw => eta_norm_pos hw
    cases c with
    | x =>
        unfold genusOneSpinDeterminant; rw [hx, Complex.ofReal_re]
        have := hp (originalEllipticTau (a / 2) (b / 2)) (by rw [tau_im]; linarith)
        positivity
    | y =>
        unfold genusOneSpinDeterminant; rw [hy, Complex.ofReal_re]
        have := hp (originalEllipticTau (2 * a) (2 * b)) (by rw [tau_im]; linarith)
        positivity
    | diagonal =>
        unfold genusOneSpinDeterminant; rw [hd, Complex.ofReal_re]
        have := hp (originalEllipticTau ((a + 1) / 2) (b / 2)) (by rw [tau_im]; linarith)
        positivity
  unfold genusOneDeligneDefect
  rw [← hkey, Real.log_mul hTpos.ne' (Real.sqrt_pos.mpr hlampos).ne', Real.log_sqrt hlampos.le]
  ring

/-- Packaged J10 anchor, with the rescaling invariance of T. -/
theorem genusOneDeligneConstant_package (a b : ℝ) (hb : 0 < b) :
    (∀ c : SpinDoubleCoverKind, genusOneDeligneDefect a b hb c = 0) ∧
    (∀ (c : SpinDoubleCoverKind) (κ : ℝ), 0 < κ →
      originalScalarZetaDeterminant
          (scalarRescaledZeta κ (originalSpinZeta a b hb (spinCoverEpsilon c)
            (spinCoverDelta c) (spinCoverCharacter_nontrivial c))) =
        genusOneSpinDeterminant a b hb c) :=
  ⟨genusOneDeligneDefect_eq_zero a b hb,
    fun c κ hκ => genusOneSpinDeterminant_rescale a b hb c κ hκ⟩

end ArithCoh.Jorgenson.ForwardElliptic
