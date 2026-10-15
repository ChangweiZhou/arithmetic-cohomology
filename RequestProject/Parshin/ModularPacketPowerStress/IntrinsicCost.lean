import RequestProject.Parshin.ModularPacketPowerStress.Supports
import RequestProject.Parshin.ModularPacketPowerStress.InertiaLedger
import RequestProject.Parshin.IntrinsicDescent.OddDiscriminant
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Cost
open ArithCoh.Parshin.IntrinsicDescent
open ArithCoh.Parshin.AbsoluteBudgetCorestriction

/-- Distinct support sets can be charged to a single relative different
ledger. The cusp's old cubic charge is in the base field, not repeated here. -/
theorem three_support_account {P : Type*} [DecidableEq P]
    (a b c : Finset P) (cost actual : P → ℝ)
    (hab : Disjoint a b) (hac : Disjoint a c) (hbc : Disjoint b c)
    (hlocal : ∀ p ∈ a ∪ b ∪ c, cost p ≤ actual p) :
    (∑ p ∈ a, cost p)+(∑ p ∈ b, cost p)+(∑ p ∈ c, cost p) ≤
      ∑ p ∈ a ∪ b ∪ c, actual p := by
  have hu : Disjoint (a ∪ b) c := Finset.disjoint_union_left.mpr ⟨hac,hbc⟩
  rw [← Finset.sum_union hab,← Finset.sum_union hu]
  exact Finset.sum_le_sum hlocal

/-- I3 for an arbitrary stable field F after the moduli containment and
the complete relative-different accounts have been realized. Odd transfer
does not charge the fixed quadratic constant extension to the score. -/
theorem intrinsic_field_cost
    (F F' L : Type*) [Field F] [Field F'] [Field L]
    [NumberField F] [NumberField F'] [NumberField L]
    (C3 Aodd Vodd Ounit relative : ℝ)
    (hbase : (2/3)*C3 ≤ OddDiscriminant.normalizedOdd L)
    (hrelative : Aodd/24+Vodd/12+Ounit/24 ≤ relative)
    (htower : OddDiscriminant.normalizedOdd L+relative ≤ OddDiscriminant.normalizedOdd F')
    (hodd : OddDiscriminant.normalizedOdd F'=OddDiscriminant.normalizedOdd F) :
    (2/3)*C3+Aodd/24+Vodd/12+Ounit/24 ≤ Tower.normalizedDiscriminant F := by
  apply OddDiscriminant.intrinsic_transfer F F' _ ?_ hodd
  linarith

theorem ordinary_score_gate
    (F : Type*) [Field F] [NumberField F]
    (W h D delta c H ell eh eD ed C3 Aodd Vodd Ounit E : ℝ)
    (hNoether : 12*h=W+D+delta-c) (hh : h=H/3+eh)
    (hD : D=(3/4)*H-ell/24+eD) (hdelta : delta=ell/9+ed)
    (herror : 12*eh-4*eD-4*ed+c ≤ E)
    (hcost : (2/3)*C3+Aodd/24+Vodd/12+Ounit/24 ≤ Tower.normalizedDiscriminant F) :
    W-3*(D+delta)-3*Tower.normalizedDiscriminant F ≤
      H-(5/18)*ell-2*C3-Aodd/8-Vodd/4-Ounit/8+E := by
  linarith
end ArithCoh.Parshin.ModularPacketPowerStress.Cost
