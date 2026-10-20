import DefectAlgebra

/-!
# An arithmetic comparison with a controlled defect

This experiment leaves the original Corollary 3.12 variant unchanged. Its new
comparison is an explicit hypothesis about the averaged arithmetic upper envelope.
The file proves consequences of that hypothesis; it does not prove the hypothesis.
In particular, the envelope is not asserted to be an IUT multiradial output region.
-/

namespace Iut

universe u v

open NumberField

namespace DefectRoute

/-- Additional allowance in the height inequality after a defect in the pilot comparison. -/
noncomputable def heightAllowance (ℓ Δ : ℝ) : ℝ :=
  4 * ℓ * Δ / (ℓ ^ 2 + ℓ - 12)

end DefectRoute

variable {AG : AnabelianGeometry.{u}} {TG : TemperedGeometry AG}

namespace Theorem110Invariants

variable {X : Corollary312VariantData.{u, v} AG TG} (inv : Theorem110Invariants X)

/-- The averaged arithmetic upper envelope of the local log-volume estimates.
It is numerical data, with no assertion that a region realizes this volume. -/
noncomputable def arithmeticEnvelope : ℝ :=
  (X.ℓ + 5) / 4 * inv.logDKtot + inv.logSQ +
    (X.ℓ + 5) * (inv.lmod * inv.logSle) +
    (X.ℓ + 5) / 4 * Real.log Real.pi - (X.ℓ + 1) / 24 * X.qPilot.logQ

/-- The proposed replacement comparison. Existence of a uniform small defect is
the remaining arithmetic obligation, not a theorem of this experiment. -/
noncomputable def ArithmeticComparison (Δ : ℝ) : Prop :=
  -(X.qPilot.logQ / (2 * X.ℓ)) ≤ inv.arithmeticEnvelope + Δ

/-- Existing local estimates give the arithmetic upper envelope. This step does
not use Corollary 3.12 or the proposed replacement comparison. -/
theorem local_rhs_le_arithmeticEnvelope (cert : Theorem110Certificate inv)
    (est : inv.LocalEstimate) : X.rhsData.rhs ≤ inv.arithmeticEnvelope := by
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = X.lstar := ⟨_, rfl⟩
  have hℓL : (X.ℓ : ℝ) = 2 * L + 1 := by
    have := two_mul_lstar_add_one (X := X)
    rw [hLdef, ← this]
    push_cast
    ring
  have hℓ7 : (7 : ℝ) ≤ X.ℓ := by exact_mod_cast cert.seven_le
  have hLpos : (0 : ℝ) < L := by linarith
  have hℓpos : (0 : ℝ) < X.ℓ := by linarith
  have hLℓ : (L : ℝ) = (X.ℓ - 1) / 2 := by linarith
  have hsum := est.rhs_le
  have hproc : X.rhsData.container.proc = Procession.standard L := by
    rw [hLdef]
    exact X.rhsData.proc_standard
  have hlen : (X.rhsData.container.proc.length : ℝ) = L := by
    rw [hproc, Procession.standard_length]
  have hs := sum_card_standard hproc
    (fun n => ∑ p ∈ inv.dst, inv.capsuleBound n p + n * Real.log Real.pi)
  beta_reduce at hs
  rw [hlen, hs] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm, sum_arch] at hsum
  simp only [sum_capsuleBound] at hsum
  have hQsum : ∑ p ∈ inv.dst, X.logQAt p = X.qPilot.logQ :=
    X.sum_logQAt cert.bad_mem_dst
  have hsum' : ∑ p ∈ inv.dst, ((inv.logDK p + 4 * inv.lmod * inv.ι p) * (L * (L + 3) / 2) -
      X.logQAt p / (2 * X.ℓ) * (L * (L + 1) * (2 * L + 1) / 6) + Real.log p * L) =
      (inv.logDKtot + 4 * inv.lmod * inv.logSle) * (L * (L + 3) / 2) -
        X.qPilot.logQ / (2 * X.ℓ) * (L * (L + 1) * (2 * L + 1) / 6) + inv.logSQ * L := by
    unfold logDKtot logSle logSQ
    rw [← hQsum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hsum'] at hsum
  apply hsum.trans
  apply (div_le_iff₀ hLpos).2
  have hform :
      (inv.logDKtot + 4 * inv.lmod * inv.logSle) * (L * (L + 3) / 2) -
        X.qPilot.logQ / (2 * X.ℓ) * (L * (L + 1) * (2 * L + 1) / 6) +
        inv.logSQ * L + Real.log Real.pi * (L * (L + 3) / 2) =
      inv.arithmeticEnvelope * L := by
    rw [hLℓ]
    unfold arithmeticEnvelope
    field_simp
    <;> ring
  exact hform.le

/-- The original variant implies the weaker numerical comparison with zero defect,
using the existing arithmetic certificate and local upper estimate. -/
theorem arithmeticComparison_of_variant (cert : Theorem110Certificate inv)
    (est : inv.LocalEstimate) (h312 : Corollary312Variant X) :
    inv.ArithmeticComparison 0 := by
  change -(X.qPilot.logQ / (2 * X.ℓ)) ≤ inv.arithmeticEnvelope + 0
  rw [add_zero]
  exact h312.trans (inv.local_rhs_le_arithmeticEnvelope cert est)

/-- Numerical Theorem 1.10 with the comparison defect displayed explicitly.
The proposed arithmetic comparison remains a hypothesis. No local region or
Corollary 3.12 hypothesis is required by this implication. -/
theorem theorem110_of_arithmeticComparison (cert : Theorem110Certificate inv)
    (pnt : PrimeCountingBound) {Δ : ℝ} (_hΔ : 0 ≤ Δ)
    (hcomp : inv.ArithmeticComparison Δ) :
    1 / 6 * X.qPilot.logQ ≤
      (1 + 20 * (X.dmod : ℝ) / X.ℓ) * (inv.logDtpd + inv.logFtpd) +
        20 * ((inv.eStar : ℝ) * X.ℓ + pnt.η) +
        DefectRoute.heightAllowance X.ℓ Δ := by
  have hℓ7 : (7 : ℝ) ≤ X.ℓ := by exact_mod_cast cert.seven_le
  have hℓpos : (0 : ℝ) < X.ℓ := by linarith
  set B : ℝ := (X.ℓ + 5) * inv.logDKtot + 4 * inv.logSQ +
    4 * (X.ℓ + 5) * (inv.lmod * inv.logSle) +
    (X.ℓ + 5) * Real.log Real.pi with hB
  have hform : inv.arithmeticEnvelope = B / 4 - (X.ℓ + 1) * X.qPilot.logQ / 24 := by
    rw [hB]
    unfold arithmeticEnvelope
    ring
  have hc := DefectRoute.comparison_cleared hℓ7 hcomp hform.le
  have h1 : -12 * X.qPilot.logQ ≤ 6 * X.ℓ * (X.ℓ + 5) * inv.logDKtot -
      X.ℓ * (X.ℓ + 1) * X.qPilot.logQ + 24 * X.ℓ * inv.logSQ +
      24 * X.ℓ * (X.ℓ + 5) * (inv.lmod * inv.logSle) +
      6 * X.ℓ * (X.ℓ + 5) * Real.log Real.pi + 24 * X.ℓ * Δ := by
    rw [hB] at hc
    nlinarith [hc]
  have hD := inv.logDKtot_nonneg
  have hS := inv.logSQ_nonneg
  have hT : 0 ≤ inv.lmod * inv.logSle :=
    mul_nonneg (Real.log_nonneg (by
      have h1 : (1 : ℝ) ≤ inv.emod := by exact_mod_cast inv.one_le_emod
      have h2 : (5 : ℝ) ≤ X.data.ℓ := by exact_mod_cast X.data.prime.five_le
      have h3 : (1 : ℝ) * 5 ≤ inv.emod * X.data.ℓ :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)
      rw [eStar_cast]
      simp only [Corollary312VariantData.ℓ]
      linarith)) inv.logSle_nonneg
  have hDF : 0 ≤ inv.logDtpd + inv.logFtpd := by
    linarith [inv.logDtpd_nonneg, inv.logFtpd_nonneg]
  have hlg0 : 0 ≤ Real.log X.ℓ := Real.log_nonneg (by linarith)
  have hlg : Real.log X.ℓ ≤ X.ℓ := by linarith [Real.log_le_sub_one_of_pos hℓpos]
  have hd : (1 : ℝ) ≤ X.dmod := by exact_mod_cast X.one_le_dmod
  have he : 552960 * (X.ℓ : ℝ) ≤ (inv.eStar : ℝ) * X.ℓ := by
    have h1 : (1 : ℝ) ≤ inv.emod := by exact_mod_cast inv.one_le_emod
    have h3 : 1 * (X.ℓ : ℝ) ≤ inv.emod * X.ℓ := mul_le_mul_of_nonneg_right h1 hℓpos.le
    rw [eStar_cast]
    linarith
  have hE : (inv.eStar : ℝ) * X.ℓ ≤ (inv.eStar : ℝ) * X.ℓ + pnt.η := by
    linarith [pnt.one_lt_η]
  have h4 := inv.lmod_mul_logSle_le pnt
  have key := DefectRoute.assembly_height_with_error hℓ7 hd hD hS hT
    log_pi_nonneg log_pi_le_two hDF hlg0 hlg he hE h1
    cert.step_ii cert.step_iii (by linarith)
  simpa [DefectRoute.heightAllowance, div_eq_mul_inv, mul_comm] using key

end Theorem110Invariants
end Iut
