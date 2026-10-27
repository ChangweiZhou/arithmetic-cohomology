/-
Portions adapted from TateCurvesTheta.TateCurve.AbelStep.
Copyright (c) 2026 LANA Project. Released under Apache 2.0.
Authors: LANA Project.
-/
import TateCurvesTheta.TateCurve.AbelStep

/-! SOURCE ONLY. Genuine factorization of the ACTUAL Tate X-difference by
weight-space division/classification. No desired addition or multiplication
identity is assumed. The scalar is constructed; its exact Euler normalization
must still be derived from actual identity-pole and shifted-theta limits. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaTateAdditionFactor
open Filter Topology TateCurvesTheta TateCurvesTheta.TateParameter
variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  (T : TateParameter K)

/-- Actual difference-family factorization, extracted from the pinned Abel
argument before its separation-only conclusion; valid for ALL off-orbit x. -/
theorem exists_X_difference_factor (b : Kˣ)
    (hb : ∀ n : ℤ,(T.q : K)^n*(b : K)≠1) :
    ∃ c : K,∀ x : Kˣ,(∀ n : ℤ,(T.q : K)^n*(x : K)≠1) →
      (T.X x-T.X b)*T.theta (-x)^2 =
        c*T.theta (-b⁻¹*x)*T.theta (-b*x) := by
  classical
  have hq0 : (T.q : K) ≠ 0 := T.q.ne_zero
  have hb0 : (b : K) ≠ 0 := b.ne_zero
  set A2 : Kˣ := (T.q * (-1))⁻¹ ^ 2 with hA2
  set A₁ : Kˣ := (T.q * (-b⁻¹)) * A2 with hA₁
  -- the difference family `G := XΘ² - X(b)·Θ²` lies in `W 2 (Aθ²)`
  have hGmem : T.IsWeightFamily 2 A2
      (fun n : ℤ => T.XThetaSqCoeff n - T.X b * T.thetaSqFam n) :=
    T.isWeightFamily_XThetaSq.sub (T.isWeightFamily_thetaSqFam.smul (T.X b))
  have hGval : ∀ x : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (x : K) ≠ 1) →
      (∑' n : ℤ, (T.XThetaSqCoeff n - T.X b * T.thetaSqFam n) * (x : K) ^ n)
        = (T.X x - T.X b) * T.theta (-x) ^ 2 := by
    intro x hx
    have h := (T.hasSum_XThetaSqCoeff hx).sub ((T.hasSum_thetaSqFam x).mul_left (T.X b))
    have hfun : (fun n : ℤ => T.XThetaSqCoeff n * (x : K) ^ n
        - T.X b * (T.thetaSqFam n * (x : K) ^ n))
        = fun n : ℤ => (T.XThetaSqCoeff n - T.X b * T.thetaSqFam n) * (x : K) ^ n := by
      funext n
      ring
    rw [hfun] at h
    rw [h.tsum_eq]
    ring
  -- one division at the block `-b⁻¹`, division point `b`
  have hM : (T.q * (-b⁻¹))⁻¹ * A₁ = A2 := by
    rw [hA₁, ← mul_assoc, inv_mul_cancel, one_mul]
  have hth1b : T.theta ((-b⁻¹ : Kˣ) * b) = 0 := by
    rw [neg_mul, inv_mul_cancel]
    exact T.theta_neg_one
  have hFb : evalAt b 2 A2 (⟨_, hGmem⟩ : T.weightSpace 2 A2) = 0 := by
    have h : (∑' n : ℤ, (T.XThetaSqCoeff n - T.X b * T.thetaSqFam n) * (b : K) ^ n) = 0 := by
      rw [hGval b hb, sub_self, zero_mul]
    exact h
  -- witness: a pair of blocks off the classes of `b`, `b⁻¹`
  obtain ⟨s, hs⟩ := T.exists_unit_avoiding {b, b⁻¹}
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hs_b : ∀ n : ℤ, (s : K) ≠ (T.q : K) ^ n * (b : K) := fun n => hs b (by simp) n
  have hs_binv : ∀ n : ℤ, (s : K) ≠ (T.q : K) ^ n * ((b⁻¹ : Kˣ) : K) := fun n =>
    hs b⁻¹ (by simp) n
  set e'' : Kˣ := (T.q * ((T.q * (-s⁻¹)) * A2))⁻¹ with he''def
  have hmul2 : (T.q * (-s⁻¹))⁻¹ * (T.q * e'')⁻¹ = A2 := by
    rw [he''def, hA2]
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    field_simp
  have he''val : ((e'' : Kˣ) : K) = -(s : K) := by
    rw [he''def, hA2]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    field_simp
  have hgmem : T.IsWeightFamily 2 A2
      (fun n : ℤ => ∑' m : ℤ, T.thetaBlock (-s⁻¹) (n - m) * T.thetaBlock e'' m) := by
    have h := (isWeightFamily_thetaBlock (t := T) (-s⁻¹)).conv
      (isWeightFamily_thetaBlock (t := T) e'')
    rw [hmul2] at h
    exact h
  have hgne : evalAt b 2 A2 (⟨_, hgmem⟩ : T.weightSpace 2 A2) ≠ 0 := by
    have hval : evalAt b 2 A2 (⟨_, hgmem⟩ : T.weightSpace 2 A2)
        = T.theta (-s⁻¹ * b) * T.theta (e'' * b) :=
      (T.hasSum_doubleBlock (-s⁻¹) e'' b).tsum_eq
    rw [hval]
    refine mul_ne_zero ?_ ?_
    · intro h0
      obtain ⟨k, hk⟩ := (T.theta_eq_zero_iff _).mp h0
      rw [Units.val_mul, Units.val_neg, Units.val_inv_eq_inv_val, neg_mul, neg_inj] at hk
      refine hs_b (-k) ?_
      rw [zpow_neg, ← hk, mul_inv, inv_inv, inv_mul_cancel_right₀ hb0]
    · intro h0
      obtain ⟨k, hk⟩ := (T.theta_eq_zero_iff _).mp h0
      rw [Units.val_mul, he''val, neg_mul, neg_inj] at hk
      refine hs_binv k ?_
      rw [Units.val_inv_eq_inv_val, ← hk, mul_inv_cancel_right₀ hb0]
  obtain ⟨H₁, hH₁⟩ := exists_convBlock_eq' (t := T) (k := 1) (A := A₁)
    one_pos (-b⁻¹) hM hth1b (⟨_, hgmem⟩ : T.weightSpace 2 A2) hgne
    (⟨_, hGmem⟩ : T.weightSpace 2 A2) hFb
  have hH₁' : ∀ n : ℤ, (∑' m : ℤ, T.thetaBlock (-b⁻¹) (n - m) * (H₁ : ℤ → K) m)
      = T.XThetaSqCoeff n - T.X b * T.thetaSqFam n := hH₁
  -- classify the weight-one quotient and compute its block point: `e₄ = -b`
  have hcl := w1_eq_smul_thetaBlock (t := T) H₁.2
  have he₄val : (((T.q * A₁)⁻¹ : Kˣ) : K) = -(b : K) := by
    rw [hA₁, hA2]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    field_simp
  have hH₁ser : ∀ x : Kˣ, (∑' n : ℤ, (H₁ : ℤ → K) n * (x : K) ^ n)
      = (H₁ : ℤ → K) 0 * T.theta ((T.q * A₁)⁻¹ * x) := by
    intro x
    calc (∑' n : ℤ, (H₁ : ℤ → K) n * (x : K) ^ n)
        = ∑' n : ℤ, (H₁ : ℤ → K) 0 * (T.thetaBlock ((T.q * A₁)⁻¹) n * (x : K) ^ n) := by
          refine tsum_congr fun n => ?_
          conv_lhs => rw [hcl]
          simp [mul_assoc]
      _ = (H₁ : ℤ → K) 0 * T.theta ((T.q * A₁)⁻¹ * x) := by
          rw [tsum_mul_left, tsum_thetaBlock]
  have hGfac : ∀ x : Kˣ, (∀ n : ℤ, (T.q : K) ^ n * (x : K) ≠ 1) →
      (T.X x - T.X b) * T.theta (-x) ^ 2
        = T.theta (-b⁻¹ * x) * ((H₁ : ℤ → K) 0 * T.theta ((T.q * A₁)⁻¹ * x)) := by
    intro x hx
    rw [← hGval x hx, T.tsum_eq_theta_mul_of_forall_conv_eq H₁ hH₁' x, hH₁ser x]
  have he₄ : (T.q * A₁)⁻¹ = -b := Units.ext he₄val
  refine ⟨(H₁ : ℤ→K) 0,fun x hx => ?_⟩
  have h := hGfac x hx
  rw [he₄] at h
  simpa only [mul_assoc,mul_left_comm,mul_comm] using h

end Iut.SourceFaithful.GateANativeThetaTateAdditionFactor
#print axioms Iut.SourceFaithful.GateANativeThetaTateAdditionFactor.exists_X_difference_factor
