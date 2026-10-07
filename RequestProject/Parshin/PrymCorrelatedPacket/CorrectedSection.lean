import RequestProject.Parshin.PrymCorrelatedPacket.CorrectedLine
import RequestProject.Parshin.PrymCorrelatedPacket.SectionTensor

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField

namespace ArithCoh.Parshin.PrymCorrelatedPacket

/-! Actual common sections of the packet and corrected tensor line. Their
finite and infinite contributions follow from section compatibility at the
same number-field element. No geometric section, divisor estimate, metric
estimate, or final adelic inequality is assumed or constructed. -/

variable {K : Type*} [Field K] [NumberField K]
open MetrizedFractionalLine PrymAdelicPacket

def packetSection (c₂ : K) (c : Fin 63 → K) : K :=
  c₂ ^ 63 * ∏ i, ((c i)⁻¹) ^ 6

omit [NumberField K] in
theorem packetSection_ne_zero {c₂ : K} {c : Fin 63 → K}
    (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0) : packetSection c₂ c ≠ 0 :=
  mul_ne_zero (pow_ne_zero 63 h₂)
    (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 6 (inv_ne_zero (hc i))))

theorem packetSection_finiteSectionDegree (target : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) {c₂ : K} {c : Fin 63 → K}
    (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0) :
    (fractionalPacket target roots).finiteSectionDegree (packetSection c₂ c) =
      63 * target.finiteSectionDegree c₂ - 6 * ∑ i, (roots i).finiteSectionDegree (c i) := by
  have hroot : ∀ i,
      ((roots i).dual.tensorPower 6).finiteSectionDegree (((c i)⁻¹)^6) =
        -6 * (roots i).finiteSectionDegree (c i) := by
    intro i
    rw [finiteSectionDegree_tensorPower _ (inv_ne_zero (hc i)) 6,
      finiteSectionDegree_dual _ (hc i)]
    norm_num
  rw [fractionalPacket, Fintype.card_fin, packetSection,
    finiteSectionDegree_tensor _ _ (pow_ne_zero 63 h₂)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 6 (inv_ne_zero (hc i)))),
    finiteSectionDegree_tensorPower _ h₂ 63,
    finiteSectionDegree_finiteTensor _ _ (fun i => pow_ne_zero 6 (inv_ne_zero (hc i)))]
  simp_rw [hroot]
  norm_num
  rw [← Finset.mul_sum]
  ring

theorem packetSection_infiniteSectionLogNorm (target : MetrizedFractionalLine K)
    (roots : Fin 63 → MetrizedFractionalLine K) {c₂ : K} {c : Fin 63 → K}
    (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0) :
    (fractionalPacket target roots).infiniteSectionLogNorm (packetSection c₂ c) =
      63 * target.infiniteSectionLogNorm c₂ - 6 * ∑ i, (roots i).infiniteSectionLogNorm (c i) := by
  have hroot : ∀ i,
      ((roots i).dual.tensorPower 6).infiniteSectionLogNorm (((c i)⁻¹)^6) =
        -6 * (roots i).infiniteSectionLogNorm (c i) := by
    intro i
    rw [infiniteSectionLogNorm_tensorPower _ (inv_ne_zero (hc i)) 6,
      infiniteSectionLogNorm_dual]
    norm_num
  rw [fractionalPacket, Fintype.card_fin, packetSection,
    infiniteSectionLogNorm_tensor _ _ (pow_ne_zero 63 h₂)
      (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero 6 (inv_ne_zero (hc i)))),
    infiniteSectionLogNorm_tensorPower _ h₂ 63,
    infiniteSectionLogNorm_finiteTensor _ _ (fun i => pow_ne_zero 6 (inv_ne_zero (hc i)))]
  simp_rw [hroot]
  norm_num
  rw [← Finset.mul_sum]
  ring

def correctedSection (c₂ : K) (c v : Fin 63 → K) (a e₂ : K)
    (e : Fin 63 → K) : K :=
  packetSection c₂ c ^ 12 * (∏ i, v i) ^ 36 * a ^ 315 *
    (e₂⁻¹) ^ 63 * (∏ i, e i) ^ 6

omit [NumberField K] in
theorem correctedSection_ne_zero {c₂ : K} {c v : Fin 63 → K} {a e₂ : K}
    {e : Fin 63 → K} (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (ha : a ≠ 0) (he₂ : e₂ ≠ 0) (he : ∀ i, e i ≠ 0) :
    correctedSection c₂ c v a e₂ e ≠ 0 := by
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero 12 (packetSection_ne_zero h₂ hc))
          (pow_ne_zero 36 (Finset.prod_ne_zero_iff.mpr (fun i _ => hv i))))
        (pow_ne_zero 315 ha)) (pow_ne_zero 63 (inv_ne_zero he₂)))
    (pow_ne_zero 6 (Finset.prod_ne_zero_iff.mpr (fun i _ => he i)))

theorem correctedSection_finiteSectionDegree (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K)
    {c₂ : K} {c v : Fin 63 → K} {a e₂ : K} {e : Fin 63 → K}
    (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : a ≠ 0) (he₂ : e₂ ≠ 0) (he : ∀ i, e i ≠ 0) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).finiteSectionDegree
      (correctedSection c₂ c v a e₂ e) =
      12 * (fractionalPacket target roots).finiteSectionDegree (packetSection c₂ c) +
        36 * (∑ i, (verticalLines i).finiteSectionDegree (v i)) +
        315 * constantLine.finiteSectionDegree a - 63 * errorTarget.finiteSectionDegree e₂ +
        6 * (∑ i, (errorRootLines i).finiteSectionDegree (e i)) := by
  have hP := packetSection_ne_zero h₂ hc
  have hV : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)
  have hE : (∏ i, e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => he i)
  have hErr := finiteSectionDegree_tensorPower errorTarget.dual (inv_ne_zero he₂) 63
  rw [finiteSectionDegree_dual _ he₂, inv_pow] at hErr
  simp [correctedLine, correctedSection, finiteSectionDegree_tensor,
    finiteSectionDegree_tensorPower, finiteSectionDegree_finiteTensor,
    hP, hV, hE, ha, he₂, hv, he]
  linear_combination hErr

theorem correctedSection_infiniteSectionLogNorm (target : MetrizedFractionalLine K)
    (roots verticalLines : Fin 63 → MetrizedFractionalLine K)
    (constantLine errorTarget : MetrizedFractionalLine K)
    (errorRootLines : Fin 63 → MetrizedFractionalLine K)
    {c₂ : K} {c v : Fin 63 → K} {a e₂ : K} {e : Fin 63 → K}
    (h₂ : c₂ ≠ 0) (hc : ∀ i, c i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (ha : a ≠ 0) (he₂ : e₂ ≠ 0) (he : ∀ i, e i ≠ 0) :
    (correctedLine target roots verticalLines constantLine errorTarget errorRootLines).infiniteSectionLogNorm
      (correctedSection c₂ c v a e₂ e) =
      12 * (fractionalPacket target roots).infiniteSectionLogNorm (packetSection c₂ c) +
        36 * (∑ i, (verticalLines i).infiniteSectionLogNorm (v i)) +
        315 * constantLine.infiniteSectionLogNorm a - 63 * errorTarget.infiniteSectionLogNorm e₂ +
        6 * (∑ i, (errorRootLines i).infiniteSectionLogNorm (e i)) := by
  have hP := packetSection_ne_zero h₂ hc
  have hV : (∏ i, v i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hv i)
  have hE : (∏ i, e i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => he i)
  have hErr := infiniteSectionLogNorm_tensorPower errorTarget.dual (inv_ne_zero he₂) 63
  rw [infiniteSectionLogNorm_dual, inv_pow] at hErr
  simp [correctedLine, correctedSection, infiniteSectionLogNorm_tensor,
    infiniteSectionLogNorm_tensorPower, infiniteSectionLogNorm_finiteTensor,
    hP, hV, hE, ha, he₂, hv, he]
  linear_combination hErr

end ArithCoh.Parshin.PrymCorrelatedPacket
