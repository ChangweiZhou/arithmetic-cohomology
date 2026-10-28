module

public import RequestProject.Jorgenson.ForwardGenusOneWentworthConsistency

/-!
# Jorgenson §8: elliptic curves, in the paper's own normalization

For X = ℂ/(ℤ+τℤ), τ = a+ib, Jorgenson's Theorem 1.2 / Theorem 7.2 read

  a(1)/4 = log det Δ_{S⊗L} + (1/2) c_{Δ,ρ}(X) - log ‖θ‖²([L], τ),

with c_{Δ,ρ} = log(det*Δ_O / vol_ρ) and (equation (1.2))
‖θ‖²(z,τ) = (Im τ)^{1/2} e^{-2π (Im z)²/Im τ} |θ(z,τ)|².
Here S = O(½(τ+1) − 0) and [L] ∈ {0, 1/2, τ/2} runs over the degree-zero
twists making S⊗L a nontrivial spin character (diagonal, x, y).

This module proves, from the checked spectral determinants:

* (8.3): c_{Δ,fl}(X) = log ‖η‖⁴(τ) = log(b|η(τ)|⁴), for the flat metric of
  area b and for the flat area-one (Arakelov) metric alike;
* Theorem 8.2: the Theorem 1.2 / 7.2 expression vanishes, i.e. a(1) = 0;
* (8.8)–(8.9): δ(X) + 8 log 2π = -log‖Δ‖(τ) = -6 c_{Δ,Ar}(X) + a(1), with
  Faltings' explicit genus-one δ as the named input of
  ForwardGenusOneWentworthConsistency.
-/

@[expose] public noncomputable section

open Complex Real

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardFlatTorus ArithCoh.Jorgenson.ForwardJacobi

/-- Jorgenson's theta norm (1.2) in genus one. -/
def jorgensonThetaNormSq (z τ : ℂ) : ℝ := Real.sqrt τ.im * fayThetaNormSq z τ

/-- c_{Δ,fl} for the flat metric |dz|² of area b. -/
def structureConstFlat (a b : ℝ) (hb : 0 < b) : ℝ :=
  Real.log ((originalEllipticScalarDeterminant a b hb).re / b)

/-- c_{Δ,Ar} for the flat area-one (Arakelov) metric. -/
def structureConstArakelov (a b : ℝ) (hb : 0 < b) : ℝ :=
  Real.log ((arakelovEllipticScalarDeterminant a b hb).re / 1)

/-- (8.3): c_{Δ,fl} = log ‖η‖⁴ = log(b|η|⁴), the same for both flat metrics. -/
theorem equation_8_3 (a b : ℝ) (hb : 0 < b) :
    structureConstFlat a b hb = Real.log (b * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4) ∧
    structureConstArakelov a b hb =
      Real.log (b * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4) := by
  constructor
  · unfold structureConstFlat
    rw [originalEllipticScalarDeterminant_eq_eta, Complex.ofReal_re]
    congr 1
    field_simp
  · unfold structureConstArakelov
    rw [arakelovEllipticScalarDeterminant_eq_eta, Complex.ofReal_re, div_one]

/-- The genus-one Theorem 1.2 / 7.2 right-hand side (times 4), in Jorgenson's
normalization, for the three nontrivial spin characters. -/
def jorgensonGenusOneA (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) : ℝ :=
  4 * (Real.log (genusOneSpinDeterminant a b hb c).re + structureConstFlat a b hb / 2 -
    Real.log (jorgensonThetaNormSq (genusOneSpinPoint (originalEllipticTau a b) c)
      (originalEllipticTau a b)))

/-- Jorgenson's expression equals the Wentworth Definition 3.2 defect (up to sign
convention −a/4 versus a/4). -/
theorem jorgensonGenusOneA_eq_neg_defect (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    jorgensonGenusOneA a b hb c = -genusOneDeligneDefect a b hb c := by
  have hτ : 0 < (originalEllipticTau a b).im := by rw [tau_im]; exact hb
  have hE := eta_norm_pos hτ
  have hkey := genusOne_T_sqrtLambda_eq_theta a b hb c
  have hlam : (genusOneFaltingsLambda a b hb).re =
      ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 4 := by
    rw [genusOneFaltingsLambda_eq, Complex.ofReal_re]
  have hT : 0 < (genusOneSpinDeterminant a b hb c).re := by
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
  have hfay : 0 < fayThetaNormSq (genusOneSpinPoint (originalEllipticTau a b) c)
      (originalEllipticTau a b) := by
    rw [← hkey, hlam]
    exact mul_pos hT (Real.sqrt_pos.mpr (by positivity))
  have hb' : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  unfold jorgensonGenusOneA genusOneDeligneDefect jorgensonThetaNormSq
  rw [tau_im, (equation_8_3 a b hb).1, Real.log_mul hb'.ne' hfay.ne', hlam,
    Real.log_mul hb.ne' (by positivity), Real.log_sqrt hb.le, Real.log_pow]
  ring

/-- Theorem 8.2: a(1) = 0 in Jorgenson's normalization. -/
theorem theorem_8_2 (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    jorgensonGenusOneA a b hb c = 0 := by
  rw [jorgensonGenusOneA_eq_neg_defect, genusOneDeligneDefect_eq_zero, neg_zero]

/-- (8.8)–(8.9): δ(X) + 8 log 2π = -log‖Δ‖ = -6 c_{Δ,Ar}(X) + a(1). -/
theorem equations_8_8_8_9 (a b : ℝ) (hb : 0 < b) (c : SpinDoubleCoverKind) :
    faltingsDeltaGenusOne a b + 8 * Real.log (2 * π) =
      -Real.log (b ^ 6 * ‖ModularForm.eta (originalEllipticTau a b)‖ ^ 24) ∧
    faltingsDeltaGenusOne a b + 8 * Real.log (2 * π) =
      -6 * structureConstArakelov a b hb + jorgensonGenusOneA a b hb c := by
  refine ⟨by unfold faltingsDeltaGenusOne; ring, ?_⟩
  rw [theorem_8_2, faltingsDeltaGenusOne_eq_arakelovDeterminant a b hb, structureConstArakelov,
    div_one]
  ring

end ArithCoh.Jorgenson.ForwardElliptic
