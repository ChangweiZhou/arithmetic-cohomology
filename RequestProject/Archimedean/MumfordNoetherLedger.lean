import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Exponent ledger: Mumford's relation and Noether's formula (Faltings 1984, p. 411)

Faltings, *Calculus on arithmetic surfaces*, §6, writes in additive notation on the moduli
stack, for a semistable family `p : X → B`:

* Mumford: `λ(p_*ω)^{⊗13} ≅ λ(p_*(ω^{⊗2})) ⊗ O(Δ)`.
* Noether: `12 · deg p_*ω = ⟨ω,ω⟩ + δ` (Theorem 6: `χ(ω) = (⟨ω,ω⟩ + δ)/12`).

This file records the integer-exponent consequences in any additive group of line-bundle classes.
It does not assert the isomorphisms; it only shows what the exponents force.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Archimedean.MumfordNoetherLedger

variable {A : Type*} [AddCommGroup A]

/-- From Mumford (`13 λ₁ = λ₂ + Δ`) and Noether (`12 λ₁ = W + δ`), the class `λ₂` is
`λ₁ + W + δ − Δ`. Here `λ₁ = λ(p_*ω)`, `λ₂ = λ(p_*ω^{⊗2})`, `W = ⟨ω,ω⟩`. -/
theorem lambda2_from_mumford_noether (lam1 lam2 W δ Δ : A)
    (hN : (12 : ℕ) • lam1 = W + δ) (hM : (13 : ℕ) • lam1 = lam2 + Δ) :
    lam2 = lam1 + W + δ - Δ := by
  have h13 : (13 : ℕ) • lam1 = (12 : ℕ) • lam1 + lam1 := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, add_nsmul, one_nsmul]
  have h := hM
  rw [h13, hN] at h
  calc lam2 = (lam2 + Δ) - Δ := by abel
    _ = (W + δ + lam1) - Δ := by rw [← h]
    _ = lam1 + W + δ - Δ := by abel

/-- The Noether relation alone gives `λ₁` modulo the discriminant contribution:
`12 · λ₁ − δ = ⟨ω,ω⟩`. This is the form used when the Mumford relation is not available. -/
theorem weight_from_noether (lam1 W δ : A) (hN : (12 : ℕ) • lam1 = W + δ) :
    W = (12 : ℕ) • lam1 - δ := by
  rw [hN]; abel

end ArithCoh.Archimedean.MumfordNoetherLedger
