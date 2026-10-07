import RequestProject.Parshin.PrymKernelObstructions.Normalization
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymTorsionBudget

/-!
Exact scalar consumers for the full root packet. The inputs are the
individual Quillen RR identities, the individual Quillen-to-L² metric
identities, and the symmetric-quotient determinant metric identities.
No RR theorem, arithmetic realization, torsion estimate, or final height
inequality is asserted. Analytic torsion, cohomological torsion, lattice
changes, and any RR remainders are separate measured terms.
-/

variable {I : Type*} [Fintype I]

/-- Analytic metric correction with convention τ=deg_Q−deg_L². This
definition is exact and does not include the sizes of torsion H¹. -/
def averagedTorsion (τ : I → ℝ) (τ₂ : ℝ) : ℝ :=
  -τ₂ + (6 / (Fintype.card I : ℝ)) * ∑ i, τ i

/-- Normalized full-packet L² ledger, retaining the symmetric-quotient
archimedean coefficient d log 2. -/
def fullPacketBudget (q τ : I → ℝ) (q₂ τ₂ d : ℝ) : ℝ :=
  q₂ - (6 / (Fintype.card I : ℝ)) * (∑ i, q i) -
    d * Real.log 2 + averagedTorsion τ τ₂

def fullPacketRemainder (V τ : I → ℝ) (κ d τ₂ : ℝ) : ℝ :=
  -(36 / (Fintype.card I : ℝ)) * (∑ i, V i) - 5*κ*d -
    12*d*Real.log 2 + 12*averagedTorsion τ τ₂

/-- RR errors remain separate from the analytic metric corrections. -/
def averagedRRError (ε : I → ℝ) (ε₂ : ℝ) : ℝ :=
  ε₂ - (6 / (Fintype.card I : ℝ)) * ∑ i, ε i

/-- Summation of the actual individual RR inputs. -/
theorem summed_root_RR (q V ε : I → ℝ) (W D κ d : ℝ)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d+ε i) :
    12*(∑ i, q i) = (Fintype.card I : ℝ)*(W+D+κ*d) +
      6*(∑ i, V i) + ∑ i, ε i := by
  have h := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
    (fun i _ => hroot i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,← Finset.mul_sum] at h
  linear_combination h

/-- The full packet identity is derived from every displayed RR equality.
The final budget or its upper bound is not an input. -/
theorem full_packet_RR_with_error (hN : 0 < Fintype.card I)
    (q V τ ε : I → ℝ) (q₂ W D κ d τ₂ ε₂ : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d+ε₂)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d+ε i) :
    12*fullPacketBudget q τ q₂ τ₂ d =
      7*W-5*D+fullPacketRemainder V τ κ d τ₂+averagedRRError ε ε₂ := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hN)
  have hs := summed_root_RR q V ε W D κ d hroot
  have hq₂ : q₂ = (13*W+D+κ*d+ε₂)/12 := by linarith
  have hq : (∑ i, q i) = ((Fintype.card I : ℝ)*(W+D+κ*d) +
      6*(∑ i, V i) + ∑ i, ε i)/12 := by linarith
  unfold fullPacketBudget fullPacketRemainder averagedRRError
  rw [hq₂,hq]
  field_simp [hcard]
  ring

theorem full_packet_RR (hN : 0 < Fintype.card I)
    (q V τ : I → ℝ) (q₂ W D κ d τ₂ : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d) :
    12*fullPacketBudget q τ q₂ τ₂ d =
      7*W-5*D+fullPacketRemainder V τ κ d τ₂ := by
  have h := full_packet_RR_with_error hN q V τ (fun _ => 0)
    q₂ W D κ d τ₂ 0 (by simpa using h₂) (fun i => by simpa using hroot i)
  simpa [averagedRRError] using h

/-- H¹ torsion and changed integral extensions contribute their own exact
correction. They are not counted as analytic torsion. -/
def cohomologicalBudgetCorrection (t : I → ℝ) (t₂ cE cF : ℝ) : ℝ :=
  t₂ - (6 / (Fintype.card I : ℝ)) * (∑ i, t i) +
    cF - (2 / (Fintype.card I : ℝ)) * cE

/-- Individual metric and symmetric-square inputs derive the normalized
direct-image ledger. The source and target discrepancies remain explicit.
Each displayed input is a degree identity, not a final inequality. -/
theorem direct_image_metric_ledger (hN : 0 < Fintype.card I)
    (q τ t e sym : I → ℝ)
    (q₂ τ₂ t₂ e₂ d cE cF source target : ℝ)
    (he : ∀ i, e i = q i+t i-τ i)
    (he₂ : e₂ = q₂+t₂-τ₂)
    (hsym : ∀ i, sym i = 3*e i+(d/2)*Real.log 2)
    (hsource : source = (∑ i, sym i)+cE)
    (htarget : target = e₂+cF) :
    target-(2/(Fintype.card I : ℝ))*source =
      fullPacketBudget q τ q₂ τ₂ d + cohomologicalBudgetCorrection t t₂ cE cF := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hsymSum : (∑ i, sym i) =
      3*(∑ i, q i)+3*(∑ i, t i)-3*(∑ i, τ i)+
        (Fintype.card I : ℝ)*(d/2)*Real.log 2 := by
    calc
      _ = ∑ i, (3*(q i+t i-τ i)+(d/2)*Real.log 2) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hsym i,he i]
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
          Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
        ring
  rw [hsource,htarget,he₂,hsymSum]
  unfold fullPacketBudget averagedTorsion cohomologicalBudgetCorrection
  field_simp [hcard]
  ring

/-- Complete direct-image RR consumer, including independent RR errors,
analytic torsion, H¹ torsion, and lattice changes. -/
theorem direct_image_RR_with_error (hN : 0 < Fintype.card I)
    (q V τ t ε e sym : I → ℝ)
    (q₂ W D κ d τ₂ t₂ ε₂ e₂ cE cF source target : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d+ε₂)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d+ε i)
    (he : ∀ i, e i = q i+t i-τ i)
    (he₂ : e₂ = q₂+t₂-τ₂)
    (hsym : ∀ i, sym i = 3*e i+(d/2)*Real.log 2)
    (hsource : source = (∑ i, sym i)+cE)
    (htarget : target = e₂+cF) :
    12*(target-(2/(Fintype.card I : ℝ))*source) =
      7*W-5*D+fullPacketRemainder V τ κ d τ₂+averagedRRError ε ε₂+
        12*cohomologicalBudgetCorrection t t₂ cE cF := by
  rw [direct_image_metric_ledger hN q τ t e sym q₂ τ₂ t₂ e₂ d cE cF
    source target he he₂ hsym hsource htarget,mul_add,
    full_packet_RR_with_error hN q V τ ε q₂ W D κ d τ₂ ε₂ h₂ hroot]

theorem averaged_torsion_63 (τ : Fin 63 → ℝ) (τ₂ : ℝ) :
    averagedTorsion τ τ₂ = -τ₂+(2/21:ℝ)*(∑ i, τ i) := by
  norm_num [averagedTorsion]

theorem full_packet_budget_63 (q τ : Fin 63 → ℝ) (q₂ τ₂ d : ℝ) :
    fullPacketBudget q τ q₂ τ₂ d =
      q₂-(2/21:ℝ)*(∑ i, q i)-d*Real.log 2-τ₂+(2/21:ℝ)*(∑ i, τ i) := by
  norm_num [fullPacketBudget,averagedTorsion]
  ring

theorem full_packet_remainder_63 (V τ : Fin 63 → ℝ) (κ d τ₂ : ℝ) :
    fullPacketRemainder V τ κ d τ₂ =
      -(4/7:ℝ)*(∑ i, V i)-5*κ*d-12*d*Real.log 2-
        12*τ₂+(8/7:ℝ)*(∑ i, τ i) := by
  norm_num [fullPacketRemainder,averagedTorsion]
  ring

theorem full_packet_RR_63 (q V τ : Fin 63 → ℝ) (q₂ W D κ d τ₂ : ℝ)
    (h₂ : 12*q₂ = 13*W+D+κ*d)
    (hroot : ∀ i, 12*q i = W+D+6*V i+κ*d) :
    12*fullPacketBudget q τ q₂ τ₂ d =
      7*W-5*D-(4/7:ℝ)*(∑ i, V i)-5*κ*d-12*d*Real.log 2-
        12*τ₂+(8/7:ℝ)*(∑ i, τ i) := by
  rw [full_packet_RR (by norm_num) q V τ q₂ W D κ d τ₂ h₂ hroot,
    full_packet_remainder_63]
  ring

/-- A pair ledger is a scalar expression; its definition does not assert
that the selected pair's geometric multiplication map is invertible. -/
def pairBudget (q τ : I → ℝ) (q₂ τ₂ d : ℝ) (i j : I) : ℝ :=
  q₂-3*(q i+q j)-d*Real.log 2-τ₂+3*(τ i+τ j)

/-- Each root occurs 62 times in each ordered position. The sum is an
actual sum over distinct ordered pairs, not a supplied average identity. -/
theorem ordered_pair_budget_sum_63 (q τ : Fin 63 → ℝ) (q₂ τ₂ d : ℝ) :
    (∑ i : Fin 63, ∑ j ∈ Finset.univ.erase i, pairBudget q τ q₂ τ₂ d i j) =
      3906*fullPacketBudget q τ q₂ τ₂ d := by
  have h := PrymKernelObstructions.orderedPairClassSum_identity
    (q₂-τ₂-d*Real.log 2) (fun i : Fin 63 => 3*(q i-τ i))
  have hpair : ∀ i j, pairBudget q τ q₂ τ₂ d i j =
      (q₂-τ₂-d*Real.log 2)-3*(q i-τ i)-3*(q j-τ j) := by
    intro i j
    unfold pairBudget
    ring
  simp only [hpair] at ⊢
  unfold PrymKernelObstructions.orderedPairClassSum at h
  rw [h]
  norm_num [PrymKernelObstructions.normalizedPacketClass,fullPacketBudget,
    averagedTorsion,zsmul_eq_mul]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem ordered_pair_budget_average_63 (q τ : Fin 63 → ℝ) (q₂ τ₂ d : ℝ) :
    (1/3906:ℝ)*(∑ i : Fin 63, ∑ j ∈ Finset.univ.erase i,
      pairBudget q τ q₂ τ₂ d i j) = fullPacketBudget q τ q₂ τ₂ d := by
  rw [ordered_pair_budget_sum_63]
  ring

end ArithCoh.Parshin.PrymTorsionBudget
