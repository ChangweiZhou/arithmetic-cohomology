import Mathlib.Tactic

/-!
# Relations among the genus-3 ledgers

All quantities are real numbers attached to one model with one metric
convention.  Nothing here produces a ledger geometrically; the point is to
record exactly which combinations are equivalent, so that a geometric proof
of any two is known to give the third, and so the open archimedean input is
isolated as a single identity.

* (N)  Noether:        `12 h = W + D + δ - c`
* (DP) Deligne--Petri: `W = 3 h + Ind + A`
* (M)  modular:        `18 h = 2 Ind + 2 D - S`
* (Arch) archimedean compatibility: `S = 24 c - 2 A - 2 δ`.
-/

set_option autoImplicit false
namespace ArithCoh.Parshin.LooseEnds

section Triangle
variable {h W D δ c Ind A S : ℝ}

theorem M_of_N_DP (hN : 12*h = W + D + δ - c) (hDP : W = 3*h + Ind + A)
    (hArch : S = 2*c - 2*A - 2*δ) : 18*h = 2*Ind + 2*D - S := by
  linarith

theorem DP_of_N_M (hN : 12*h = W + D + δ - c) (hM : 18*h = 2*Ind + 2*D - S)
    (hArch : S = 2*c - 2*A - 2*δ) : W = 3*h + Ind + A := by
  linarith

theorem N_of_DP_M (hDP : W = 3*h + Ind + A) (hM : 18*h = 2*Ind + 2*D - S)
    (hArch : S = 2*c - 2*A - 2*δ) : 12*h = W + D + δ - c := by
  linarith

/-- Conversely, (N), (DP), (M) together force the archimedean identity. -/
theorem arch_of_N_DP_M (hN : 12*h = W + D + δ - c) (hDP : W = 3*h + Ind + A)
    (hM : 18*h = 2*Ind + 2*D - S) : S = 2*c - 2*A - 2*δ := by
  linarith

/-- Eliminating `h` from (N) and (DP). -/
theorem W_of_N_DP (hN : 12*h = W + D + δ - c) (hDP : W = 3*h + Ind + A) :
    W = (D + δ)/3 + 4/3*(Ind + A) - c/3 := by
  linarith

/-- Parshin's thickness inequality is equivalent to a Petri-index bound. -/
theorem parshin_iff_index (hN : 12*h = W + D + δ - c) (hDP : W = 3*h + Ind + A) (C : ℝ) :
    W ≤ 3*(D + δ) + C ↔ Ind ≤ 2*(D + δ) - A + c/4 + 3*C/4 := by
  constructor <;> intro hh <;> linarith

end Triangle

section DirectSection
variable {W D0 D1 H δ logΨ : ℝ}

/-- Degree of the direct section `Ψ ∈ ⟨ω,ω⟩^{⊗3}`: finite part `4H + D₀ + 9D₁`. -/
theorem direct_section_defect (hΨ : 3*W = 4*H + D0 + 9*D1 - logΨ) :
    W - 3*((D0 + D1) + δ) = 4/3*H - 8/3*D0 - 3*δ - logΨ/3 := by
  linarith

/-- The coefficients `4/3 H - 8/3 D₀` coincide with those of the reduced
hyperelliptic ledger (`ThicknessErratum.reduced_hyperelliptic_ledger`), so the
two routes differ only by an archimedean term. -/
theorem direct_section_vs_index (hΨ : 3*W = 4*H + D0 + 9*D1 - logΨ)
    {Psi : ℝ} (hIdx : W - 3*((D0 + D1) + δ) = 4/3*H - 8/3*D0 - 4*Psi) :
    logΨ/3 + 3*δ = 4*Psi := by
  linarith [direct_section_defect (δ := δ) hΨ]

/-- With no hyperelliptic contact (`H = 0`, the Picard situation) the thickness
defect is bounded by the archimedean size of `Ψ` alone. -/
theorem direct_section_nonhyperelliptic (hΨ : 3*W = D0 + 9*D1 - logΨ) (hD0 : 0 ≤ D0) :
    W - 3*((D0 + D1) + δ) ≤ -3*δ - logΨ/3 := by
  linarith

end DirectSection

section GenusTwo
variable {h W D0 D1 δ S2 logH c c' : ℝ}

/-- Genus-2 conditional: χ₁₀ ledger, Noether, a Bost-type formula for `δ`,
and upper bounds `S₂ ≤ σ`, `log‖H‖ ≤ ℓ` give a `7/5` thickness inequality. -/
theorem genus_two_seven_fifths
    (hchi : 10*h = D0 + 2*D1 - S2) (hN : 12*h = W + (D0 + D1) + δ - c)
    (hBost : δ = -S2 - 4*logH + c') (hD0 : 0 ≤ D0) {σ ℓ : ℝ}
    (hS : S2 ≤ σ) (hL : logH ≤ ℓ) :
    W ≤ 7/5*((D0 + D1) + δ) + (6/5*σ + 48/5*ℓ + c - 12/5*c') := by
  have : W - 7/5*((D0 + D1) + δ) = -6/5*D0 + 6/5*S2 + 48/5*logH + c - 12/5*c' := by
    linarith
  nlinarith

end GenusTwo

end ArithCoh.Parshin.LooseEnds
