import RequestProject.Deligne.FRR.E09Lattice
import RequestProject.Deligne.FRR.E09QLimit

/-! # E09 step (1): `g₂³ − 27 g₃²` is a cusp form with `q`-coefficient `(2π)¹²` (worker wF1)

Faltings 1984, §7, Theorem 7(b), proof step (1): on `⟨1, τ⟩`, `g₂³ − 27g₃² = (2π)¹²·Δ(τ)`.

* `frrTauDisc τ = g₂³ − 27 g₃²` for Mathlib's `PeriodPair` `(1, τ)` (`frrTauPeriodPair`);
* `frrTauDisc_div_q_tendsto`: `frrTauDisc/q → (2π)¹²`, `q = Function.Periodic.qParam 1 τ`;
* `frrDiscCusp : CuspForm Γ(1) 12`, `frrDiscCusp_apply`;
* `frrTauDisc_eq_of_unique`: for every weight-12 level-one cusp form `Δ'` with `Δ'/q → 1` of which
  `frrDiscCusp` is a multiple, `frrTauDisc τ = (2π)¹² Δ' τ`.

FRR closes the row with its built `Δ = η²⁴` (RP/Faltings/Elliptic/ModularDelta.lean:
`faltingsEllipticDeltaCusp`, `faltingsEllipticDelta_tendsto_div_q`,
`faltingsEllipticCuspForm_eq_smul_delta`); the adapter is
docs/consumer_patches/FaltingsEllipticDiscriminantIdentity.lean.
-/

set_option autoImplicit false
noncomputable section
open Complex ModularForm EisensteinSeries Filter Topology
open UpperHalfPlane hiding I
open scoped Real MatrixGroups CongruenceSubgroup

namespace ArithCoh.Deligne.FRR

/-- `Δ_W(τ) = g₂³ − 27 g₃²` of the lattice `⟨1, τ⟩`. -/
def frrTauDisc (τ : ℍ) : ℂ :=
  (frrTauPeriodPair τ).g₂ ^ 3 - 27 * (frrTauPeriodPair τ).g₃ ^ 2

/-- **Normalization**: `(g₂³ − 27 g₃²)/q → (2π)¹²` as `Im τ → ∞`. -/
theorem frrTauDisc_div_q_tendsto :
    Tendsto (fun τ : ℍ => frrTauDisc τ / Function.Periodic.qParam 1 τ) atImInfty
      (𝓝 ((2 * π : ℂ) ^ 12)) := by
  have h := frr_E4cube_sub_E6sq_div_q_tendsto.const_mul (64 * (π : ℂ) ^ 12 / 27)
  have hc : (64 * (π : ℂ) ^ 12 / 27) * 1728 = (2 * π : ℂ) ^ 12 := by ring
  rw [hc] at h
  refine h.congr fun τ => ?_
  rw [frrTauDisc, frrTau_disc_eq_E]
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
  ring

theorem frrTauDisc_isZeroAtImInfty : IsZeroAtImInfty frrTauDisc := by
  have hq := qParam_tendsto_atImInfty (h := 1) one_pos
  have h := frrTauDisc_div_q_tendsto.mul hq
  rw [mul_zero] at h
  refine h.congr fun τ => ?_
  have hq0 : Function.Periodic.qParam 1 (τ : ℂ) ≠ 0 := by
    simp [Function.Periodic.qParam, Complex.exp_ne_zero]
  field_simp

/-- `(64π¹²/27)(E₄³ − E₆²)` as a level-one modular form of weight 12. -/
def frrDiscModularForm : ModularForm Γ(1) 12 :=
  (64 * (π : ℂ) ^ 12 / 27) •
    (ModularForm.mcast (by norm_num) ((E (k := 4) (by norm_num)).mul
        ((E (k := 4) (by norm_num)).mul (E (k := 4) (by norm_num)))) -
      ModularForm.mcast (by norm_num) ((E (k := 6) (by norm_num)).mul (E (k := 6) (by norm_num))))

theorem frrDiscModularForm_coe : ⇑frrDiscModularForm = frrTauDisc := by
  funext τ
  rw [frrTauDisc, frrTau_disc_eq_E]
  show (64 * (π : ℂ) ^ 12 / 27) * (((E (k := 4) (by norm_num)).mul
      ((E (k := 4) (by norm_num)).mul (E (k := 4) (by norm_num)))) τ -
      ((E (k := 6) (by norm_num)).mul (E (k := 6) (by norm_num))) τ) = _
  simp only [ModularForm.coe_mul, Pi.mul_apply]
  ring

/-- `g₂³ − 27 g₃²` as a level-one cusp form of weight 12. -/
def frrDiscCusp : CuspForm Γ(1) 12 where
  toSlashInvariantForm := frrDiscModularForm.toSlashInvariantForm
  holo' := frrDiscModularForm.holo'
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have hγ : (⇑frrDiscModularForm) ∣[(12 : ℤ)] γ = ⇑frrDiscModularForm := by
      rw [SL_slash]
      exact frrDiscModularForm.slash_action_eq' _ ⟨γ, CongruenceSubgroup.mem_Gamma_one γ, rfl⟩
    change IsZeroAtImInfty ((⇑frrDiscModularForm) ∣[(12 : ℤ)] γ)
    rw [hγ, frrDiscModularForm_coe]
    exact frrTauDisc_isZeroAtImInfty

@[simp]
theorem frrDiscCusp_apply (τ : ℍ) : frrDiscCusp τ = frrTauDisc τ :=
  congrFun frrDiscModularForm_coe τ

/-- **E09 step (1), from uniqueness**: if `Δ'` is a weight-12 level-one cusp form with
`Δ'/q → 1`, and `g₂³ − 27g₃²` is a multiple of `Δ'` (dim S₁₂ = 1), then
`g₂³ − 27 g₃² = (2π)¹² Δ'`. -/
theorem frrTauDisc_eq_of_unique (Δ' : CuspForm Γ(1) 12)
    (hΔ : Tendsto (fun τ : ℍ => Δ' τ / Function.Periodic.qParam 1 τ) atImInfty (𝓝 1))
    (huniq : ∃ c : ℂ, frrDiscCusp = c • Δ') (τ : ℍ) :
    frrTauDisc τ = (2 * π : ℂ) ^ 12 * Δ' τ := by
  obtain ⟨c, hc⟩ := huniq
  have hpt : ∀ τ : ℍ, frrTauDisc τ = c * Δ' τ := fun τ => by
    rw [← frrDiscCusp_apply, hc]; rfl
  have h1 : Tendsto (fun τ : ℍ => frrTauDisc τ / Function.Periodic.qParam 1 τ) atImInfty
      (𝓝 (c * 1)) := by
    refine (hΔ.const_mul c).congr fun τ => ?_
    rw [hpt, mul_div_assoc]
  have hc' : c = (2 * π : ℂ) ^ 12 := by
    rw [← mul_one c]; exact tendsto_nhds_unique h1 frrTauDisc_div_q_tendsto
  rw [hpt, hc']

end ArithCoh.Deligne.FRR
