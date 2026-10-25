import GateASourceEtaConstants

/-!
Actual all-N inclusions of the source doubled radical fields in the SAME
original p-adic closure. No root branch, primitive cyclotome or action is
chosen to manufacture these maps. This supplies the coefficient-field maps
for the checked base-chain construction; integral/noetherian ring models
and the source line/action comparison are separate obligations.
-/
noncomputable section
namespace Iut.SourceFaithful.GateASourceEtaConstantsLevel
open ActualGaloisUnits ActualThetaRadicalFields GateASourceEtaConstants IntermediateField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)

/-- Retain every original root when passing from N to kN. -/
theorem tate_le_mul (N k : ℕ) (hk : 0 < k) :
    tateField p K q N ≤ tateField p K q (k * N) := by
  refine sup_le (ground_le_tate p K q (k * N)) (IntermediateField.adjoin_le_iff.mpr ?_)
  intro x hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hk
  have hyroot : y ∈ roots p K q (k * N) := by
    change y ^ (k * N) = ((q : K) : PadicAlgCl p) ∨ y ^ (k * N) = 1
    rw [pow_mul, hy]
    exact hx
  have hymem := root_mem_tate p K q (k * N) hyroot
  change x ∈ (tateField p K q (k * N)).carrier
  apply IntermediateField.mem_carrier.mpr
  rw [← hy]
  simpa only [zpow_natCast] using (tateField p K q (k * N)).pow_mem hymem (k : ℤ)

/-- Actual J-double_N embeds in J-double_(kN), with radical exponent kN. -/
theorem double_le_mul (N k : ℕ) (hk : 0 < k) :
    doubleRadicalField p K q N ≤ doubleRadicalField p K q (k * N) := by
  have hK : tateField p K q (2 * N) ≤ tateField p K q (2 * (k * N)) := by
    simpa only [Nat.mul_left_comm k 2 N] using tate_le_mul p K q (2 * N) k hk
  refine sup_le (le_trans hK le_sup_left) (IntermediateField.adjoin_le_iff.mpr ?_)
  intro x hx
  have hp : (x ^ N) ^ k ∈ tateField p K q (2 * (k * N)) := by
    simpa only [zpow_natCast] using
      (tateField p K q (2 * (k * N))).pow_mem (hK hx.2) (k : ℤ)
  apply unitRoot_mem_double p K q (k * N)
  refine ⟨hx.1, ?_⟩
  simpa only [← pow_mul, Nat.mul_comm N k] using hp

/-- Divisibility-indexed inclusion required by the source level system. -/
theorem double_le_of_dvd {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (h : N ∣ M) :
    doubleRadicalField p K q N ≤ doubleRadicalField p K q M := by
  have hk : 0 < M / N := Nat.div_pos (Nat.le_of_dvd hM h) hN
  simpa only [Nat.div_mul_cancel h] using double_le_mul p K q N (M / N) hk

/-- Canonical all-N constants map; it is literally inclusion in the original closure. -/
def levelMap {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (h : N ∣ M) :
    doubleRadicalField p K q N →ₐ[ℚ_[p]] doubleRadicalField p K q M :=
  IntermediateField.inclusion (double_le_of_dvd p K q hN hM h)

@[simp] theorem levelMap_val {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (h : N ∣ M)
    (x : doubleRadicalField p K q N) :
    (levelMap p K q hN hM h x : PadicAlgCl p) = x :=
  IntermediateField.coe_inclusion _ _

/-- Same full original GK acts compatibly at every positive level. -/
theorem levelMap_galois {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (h : N ∣ M)
    (σ : GK p K) (x : doubleRadicalField p K q N) :
    doubleGalois p K q M σ (levelMap p K q hN hM h x) =
      levelMap p K q hN hM h (doubleGalois p K q N σ x) := by
  apply Subtype.ext
  rw [doubleGalois_val, levelMap_val, levelMap_val, doubleGalois_val]
end Iut.SourceFaithful.GateASourceEtaConstantsLevel

#print axioms Iut.SourceFaithful.GateASourceEtaConstantsLevel.double_le_of_dvd
#print axioms Iut.SourceFaithful.GateASourceEtaConstantsLevel.levelMap_galois
