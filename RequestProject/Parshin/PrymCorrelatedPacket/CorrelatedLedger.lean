import RequestProject.Parshin.PrymTorsionBudget.FullPacket
import RequestProject.Parshin.PrymTorsionBudget.OneSided

/-!
# The complete correlated RR budget

The scalar consumers below retain each individual RR error, analytic metric
change, H1 torsion contribution and source/target comparison. They prove the
cancellation only after subtracting the entire remainder. No independent lower
wall for analytic torsion is required to rewrite that combined quantity.
No RR identity or global upper bound is proved by these algebraic deductions.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCorrelatedPacket

variable {I : Type*} [Fintype I]

/-- Quillen degrees with the vertical, universal and RR error corrections.
The coefficient of the vertical sum is forced by the individual RR formula. -/
def correctedQuillenBudget (q V error : I → ℝ)
    (q₂ κ d targetError : ℝ) : ℝ :=
  q₂ - (6/(Fintype.card I:ℝ))*∑ i, q i +
    (3/(Fintype.card I:ℝ))*∑ i, V i + (5/12:ℝ)*κ*d -
    PrymTorsionBudget.averagedRRError error targetError / 12

/-- Exact cancellation of torsion and symmetric-square normalization; RR
errors remain in the corrected Quillen expression with their proper signs. -/
theorem full_remainder_cancellation (q V τ error : I → ℝ)
    (q₂ κ d τ₂ targetError : ℝ) :
    PrymTorsionBudget.fullPacketBudget q τ q₂ τ₂ d -
      (PrymTorsionBudget.fullPacketRemainder V τ κ d τ₂ +
        PrymTorsionBudget.averagedRRError error targetError)/12 =
      correctedQuillenBudget q V error q₂ κ d targetError := by
  unfold PrymTorsionBudget.fullPacketBudget PrymTorsionBudget.fullPacketRemainder
    correctedQuillenBudget
  ring

/-- Derives the complete corrected direct-image budget from the individual
metric, symmetric-square and integral comparison equalities. The correction
terms are tracked and canceled, rather than separately declared bounded. -/
theorem direct_image_remainder_cancellation (hN : 0 < Fintype.card I)
    (q V τ t error e sym : I → ℝ)
    (q₂ τ₂ t₂ e₂ d κ targetError cE cF source target : ℝ)
    (he : ∀ i, e i = q i+t i-τ i)
    (he₂ : e₂ = q₂+t₂-τ₂)
    (hsym : ∀ i, sym i = 3*e i+(d/2)*Real.log 2)
    (hsource : source = (∑ i, sym i)+cE)
    (htarget : target = e₂+cF) :
    target-(2/(Fintype.card I:ℝ))*source -
      (PrymTorsionBudget.fullPacketRemainder V τ κ d τ₂ +
        PrymTorsionBudget.averagedRRError error targetError +
        12*PrymTorsionBudget.cohomologicalBudgetCorrection t t₂ cE cF)/12 =
      correctedQuillenBudget q V error q₂ κ d targetError := by
  rw [PrymTorsionBudget.direct_image_metric_ledger hN q τ t e sym
    q₂ τ₂ t₂ e₂ d cE cF source target he he₂ hsym hsource htarget]
  have h := full_remainder_cancellation q V τ error q₂ κ d τ₂ targetError
  linarith

/-- Different comparison metrics yield exactly the same corrected budget,
provided the complete corresponding analytic remainders are used. -/
theorem metric_correction_independent (q V error τ τ' : I → ℝ)
    (q₂ κ d targetError τ₂ τ₂' : ℝ) :
    PrymTorsionBudget.fullPacketBudget q τ q₂ τ₂ d -
      (PrymTorsionBudget.fullPacketRemainder V τ κ d τ₂ +
        PrymTorsionBudget.averagedRRError error targetError)/12 =
    PrymTorsionBudget.fullPacketBudget q τ' q₂ τ₂' d -
      (PrymTorsionBudget.fullPacketRemainder V τ' κ d τ₂' +
        PrymTorsionBudget.averagedRRError error targetError)/12 := by
  rw [full_remainder_cancellation, full_remainder_cancellation]

/-- The corrected RR identity is obtained from every individual coefficient
line's RR identity. None of the final packet equality or bound is an input. -/
theorem corrected_RR (hN : 0 < Fintype.card I) (q V error : I → ℝ)
    (q₂ W D κ d targetError : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d+targetError)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d+error i) :
    12*correctedQuillenBudget q V error q₂ κ d targetError = 7*W-5*D := by
  have h := PrymTorsionBudget.full_packet_RR_with_error hN q V
    (fun _ => 0) error q₂ W D κ d 0 targetError h₂ hroot
  have hc := full_remainder_cancellation q V (fun _ => 0) error q₂ κ d 0 targetError
  linarith

theorem correctedQuillenBudget_63 (q V error : Fin 63 → ℝ)
    (q₂ κ d targetError : ℝ) :
    correctedQuillenBudget q V error q₂ κ d targetError =
      q₂-(2/21:ℝ)*∑ i, q i+(1/21:ℝ)*∑ i, V i+(5/12:ℝ)*κ*d-
        (targetError-(2/21:ℝ)*∑ i, error i)/12 := by
  norm_num [correctedQuillenBudget, PrymTorsionBudget.averagedRRError]

/-- The integral scale clears the root average and the RR denominator. -/
theorem integral_scale (q V error : Fin 63 → ℝ) (q₂ κ d targetError : ℝ) :
    756*correctedQuillenBudget q V error q₂ κ d targetError =
      12*(63*q₂-6*∑ i, q i)+36*∑ i, V i+315*κ*d-
        63*targetError+6*∑ i, error i := by
  rw [correctedQuillenBudget_63]
  ring

/-- A bound for the combined quantity directly gives the height target.
This does not supply that bound or any independent global positivity theorem. -/
theorem corrected_height_iff (C W D H : ℝ) (hRR : 12*C = 7*W-5*D) :
    W ≤ 3*D+H ↔ C ≤ (4/3:ℝ)*D+(7/12:ℝ)*H := by
  constructor <;> intro h <;> linarith

/-- Algebraic counterexample to independently bounded remainders as a
necessary proof strategy. Both raw terms tend downward while their difference
already meets the corrected upper budget. It has no geometric realization. -/
theorem independent_lower_wall_unnecessary (A : ℝ) :
    ∃ B R : ℝ, R < A ∧ B-R/12 ≤ 0 ∧ 12*B = R := by
  refine ⟨(A-1)/12, A-1, ?_, ?_, ?_⟩ <;> linarith

end ArithCoh.Parshin.PrymCorrelatedPacket
