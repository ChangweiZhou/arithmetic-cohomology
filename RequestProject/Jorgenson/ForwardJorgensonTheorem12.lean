module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Jorgenson §1: the proof of Theorem 1.2 from its cited inputs

The proof evaluates the Mumford isomorphism M : detH(S) → detH(O)^{-1/2} (1.6)
twice: once with Faltings norms (via Moret-Bailly's Théorème 2.9) and once with
Quillen norms (via Deligne's theorem). All norms below are squared norms
(metrics), written in logarithmic form. Assume h⁰(S) = 0 and take α ∈ detH(S)
with |α| = 1; write M(α)² = Υ⁻¹, Υ = β⁻¹ ∧ η₁ ∧ … ∧ η_g with {η_j} Serre dual
to an L²-orthonormal basis of H⁰(K).

Inputs (named, from the paper):
* (1.7)  Moret-Bailly Thm 2.9: ‖α‖²_Fal = (2π)^{-g/2} e^{δ/8} ‖M(α)‖²_Fal;
* (1.8)  ‖M(α)‖²_Fal = ‖Υ‖_Fal^{-1}  (‖Υ‖_Fal the Faltings metric of Υ);
* (1.9)  Faltings: ‖α‖²_Fal = ‖θ‖^{-2}(0,Ω);
* (1.10) Faltings: ‖Υ‖_Fal = e^{δ/4} |β|²;
* (1.12) Serre duality: ‖Υ‖²_{L²} = |β|² vol · (2π)^g det⟨ω_i, ω_j⟩, with
  det⟨ω_i,ω_j⟩ = 1;
* Quillen: H_{Q,S}(α) = |α|²/det Δ_S, H_{Q,O}(Υ) = ‖Υ‖²_{L²}/det*Δ_O;
* Deligne: M multiplies Quillen metrics by e^{-a(g)/4}:
  H_{Q,S}(α) = e^{-a/4} · H_{Q,O}(Υ)^{-1/2}.

Proved here: (1.11) |β|² = (2π)^{-g} ‖θ‖⁴(0,Ω), the corrected (1.13)
det Δ_S = e^{a/4} [(‖θ‖⁴ vol)^{-1} det*Δ_O]^{-1/2} (the printed bracket
exponent must be -1/2), and Theorem 1.2:

  a(g)/4 = log det Δ_S + (1/2) c_{Δ}(X) - log ‖θ‖²(0,Ω),   c_Δ = log(det*Δ_O / vol).
-/

@[expose] public noncomputable section

open Real

namespace ArithCoh.Jorgenson.Theorem12

/-- The log-form inputs of the proof of Theorem 1.2. All quantities are
logarithms of positive reals. -/
structure MumfordNormData (g : ℕ) (a : ℝ) where
  /-- Faltings' delta invariant -/
  δ : ℝ
  /-- log ‖θ‖²(0,Ω) -/
  logTheta : ℝ
  /-- log ‖α‖²_Fal, log ‖M(α)‖²_Fal, log ‖Υ‖²_Fal, log |β|² -/
  logAlphaFal : ℝ
  logMAlphaFal : ℝ
  logUpsilonFalSq : ℝ
  logBeta : ℝ
  /-- log vol, log det Δ_S, log det*Δ_O -/
  logVol : ℝ
  logDetS : ℝ
  logDetO : ℝ
  /-- log ‖Υ‖²_{L²} -/
  logUpsilonL2 : ℝ
  /-- (1.7) Moret-Bailly Thm 2.9 -/
  eq_1_7 : logAlphaFal = -(g / 2 : ℝ) * Real.log (2 * π) + δ / 8 + logMAlphaFal
  /-- (1.8): ‖M(α)‖²_Fal = ‖Υ‖_Fal^{-1} = (‖Υ‖²_Fal)^{-1/2} -/
  eq_1_8 : logMAlphaFal = -logUpsilonFalSq / 2
  /-- (1.9) -/
  eq_1_9 : logAlphaFal = -logTheta
  /-- (1.10): ‖Υ‖²_Fal = e^{δ/4} |β|² -/
  eq_1_10 : logUpsilonFalSq = δ / 4 + logBeta
  /-- (1.12) Serre duality, orthonormal ω -/
  eq_1_12 : logUpsilonL2 = logBeta + logVol + g * Real.log (2 * π)
  /-- Deligne: H_{Q,S}(α) = e^{-a/4} H_{Q,O}(Υ)^{-1/2}, with |α| = 1,
  H_{Q,S}(α) = 1/det Δ_S and H_{Q,O}(Υ) = ‖Υ‖²_{L²}/det*Δ_O -/
  deligne : -logDetS = -a / 4 - (logUpsilonL2 - logDetO) / 2

namespace MumfordNormData

variable {g : ℕ} {a : ℝ} (D : MumfordNormData g a)

/-- (1.11): |β|² = (2π)^{-g} ‖θ‖⁴(0,Ω). -/
theorem eq_1_11 : D.logBeta = -(g : ℝ) * Real.log (2 * π) + 2 * D.logTheta := by
  have h7 := D.eq_1_7
  rw [D.eq_1_9, D.eq_1_8, D.eq_1_10] at h7
  linarith

/-- (1.12) with (1.11): ‖Υ‖²_{L²} = ‖θ‖⁴ vol. -/
theorem eq_1_12_value : D.logUpsilonL2 = 2 * D.logTheta + D.logVol := by
  rw [D.eq_1_12, D.eq_1_11]; ring

/-- The corrected (1.13), in log form:
log det Δ_S = a/4 + (1/2)(log(‖θ‖⁴ vol) - log det*Δ_O). -/
theorem eq_1_13 :
    D.logDetS = a / 4 + ((2 * D.logTheta + D.logVol) - D.logDetO) / 2 := by
  have h := D.deligne
  rw [D.eq_1_12_value] at h
  linarith

/-- **Theorem 1.2**: a(g)/4 = log det Δ_S + (1/2) c_Δ(X) - log ‖θ‖²(0,Ω). -/
theorem theorem_1_2 :
    a / 4 = D.logDetS + (D.logDetO - D.logVol) / 2 - D.logTheta := by
  have h := D.eq_1_13
  linarith

end MumfordNormData

end ArithCoh.Jorgenson.Theorem12
