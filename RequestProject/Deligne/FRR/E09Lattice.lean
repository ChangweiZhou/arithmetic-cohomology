import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # E09 step (1), part 1: `g₂`, `g₃` of the lattice `⟨1, τ⟩` (Deligne session, worker wF1)

* `frrTauPeriodPair τ`: Mathlib's `PeriodPair` with periods `(1, τ)`, `τ ∈ ℍ`.
* `frrTau_G_eq_tsum_eisSummand`: `G_k(⟨1,τ⟩) = Σ_{v ∈ ℤ²} (v₀τ + v₁)^{-k}`.
* `frrTau_G_eq_E`: `G_k = 2ζ(k)·E_k(τ)` (k ≥ 3), Mathlib's normalized `ModularForm.E`.
* `frr_riemannZeta_six`: `ζ(6) = π⁶/945`.
* `frrTau_g₂_eq`, `frrTau_g₃_eq`: `g₂ = (4π⁴/3)E₄`, `g₃ = (8π⁶/27)E₆`.
* `frrTau_disc_eq_E`: `g₂³ − 27g₃² = (64π¹²/27)(E₄³ − E₆²)`.
-/

set_option autoImplicit false
noncomputable section
open Complex UpperHalfPlane ModularForm EisensteinSeries
open scoped Real

namespace ArithCoh.Deligne.FRR

theorem frrTau_indep (τ : ℍ) : LinearIndependent ℝ ![(1 : ℂ), (τ : ℂ)] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have him := congrArg Complex.im h
  simp at him
  have ht : t = 0 := by
    rcases him with h1 | h1
    · exact h1
    · exact absurd h1 (ne_of_gt τ.im_pos)
  subst ht
  simpa using h

/-- The period pair `(1, τ)` of the lattice `⟨1, τ⟩`. -/
def frrTauPeriodPair (τ : ℍ) : PeriodPair := ⟨1, τ, frrTau_indep τ⟩

theorem frrTau_G_eq_tsum_eisSummand (τ : ℍ) (k : ℕ) :
    (frrTauPeriodPair τ).G k = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
  let L := frrTauPeriodPair τ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans L.latticeEquivProd.toEquiv.symm
  rw [PeriodPair.G, ← e.tsum_eq]
  refine tsum_congr fun v => ?_
  have he : ((e v : L.lattice) : ℂ) = (v 1 : ℂ) * 1 + (v 0 : ℂ) * τ := by
    have h := PeriodPair.latticeEquiv_symm_apply L (v 1, v 0)
    simpa [e, L, frrTauPeriodPair] using h
  rw [he, eisSummand, zpow_neg, zpow_natCast]
  congr 2
  ring

theorem frr_bernoulli_six : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  simp [Finset.sum_range_succ, bernoulli'_four, bernoulli'_three, bernoulli'_two,
    bernoulli'_one, bernoulli'_zero, Nat.choose]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [h5]; norm_num

theorem frr_riemannZeta_six : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  norm_num [frr_bernoulli_six, Nat.factorial] at h
  rw [h]; ring

theorem frr_E_apply {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := by
  rw [E, ModularForm.IsGLPos.smul_apply]
  rfl

theorem frrTau_G_eq_E {k : ℕ} (hk : 3 ≤ k) (τ : ℍ) :
    (frrTauPeriodPair τ).G k = 2 * riemannZeta k * E hk τ := by
  rw [frrTau_G_eq_tsum_eisSummand, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    frr_E_apply]
  ring

theorem frrTau_g₂_eq (τ : ℍ) :
    (frrTauPeriodPair τ).g₂ = 4 * (π : ℂ) ^ 4 / 3 * E (k := 4) (by norm_num) τ := by
  rw [PeriodPair.g₂, frrTau_G_eq_E (k := 4) (by norm_num)]
  push_cast
  rw [riemannZeta_four]
  ring

theorem frrTau_g₃_eq (τ : ℍ) :
    (frrTauPeriodPair τ).g₃ = 8 * (π : ℂ) ^ 6 / 27 * E (k := 6) (by norm_num) τ := by
  rw [PeriodPair.g₃, frrTau_G_eq_E (k := 6) (by norm_num)]
  push_cast
  rw [frr_riemannZeta_six]
  ring

/-- `g₂³ − 27 g₃² = (64 π¹² / 27) (E₄³ − E₆²)` on `⟨1, τ⟩`. -/
theorem frrTau_disc_eq_E (τ : ℍ) :
    (frrTauPeriodPair τ).g₂ ^ 3 - 27 * (frrTauPeriodPair τ).g₃ ^ 2 =
      64 * (π : ℂ) ^ 12 / 27 *
        (E (k := 4) (by norm_num) τ ^ 3 - E (k := 6) (by norm_num) τ ^ 2) := by
  rw [frrTau_g₂_eq, frrTau_g₃_eq]
  ring

end ArithCoh.Deligne.FRR
