import RequestProject.Parshin.MovingQuartic.PrimitiveBoundary
import Mathlib.Tactic

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.RationalBoundary
open scoped BigOperators
open MovingQuartic

/-- Homogenization of the degree-30 primitive candidate, over any ring. -/
def qhom {R : Type*} [CommRing R] (u v : R) : R :=
  ∑ i : Fin 16, (primitiveCoefficients i : R)*u^(2*i.val)*v^(30-2*i.val)

/-- The corrected integral degree-36 form. Not an asserted geometric divisor. -/
def boundary (u v : ℤ) : ℤ := 100*v^6*qhom u v

theorem qhom_scale {R : Type*} [CommRing R] (l u v : R) :
    qhom (l*u) (l*v) = l^30*qhom u v := by
  unfold qhom
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : 2*i.val+(30-2*i.val)=30 := by omega
  simp only [mul_pow]
  calc _ = (l^(2*i.val)*l^(30-2*i.val))*((primitiveCoefficients i:R)*u^(2*i.val)*v^(30-2*i.val)) := by ring
       _ = _ := by rw [← pow_add,hi]

theorem boundary_scale (l u v : ℤ) : boundary (l*u) (l*v) = l^36*boundary u v := by
  unfold boundary
  rw [qhom_scale,mul_pow]
  ring

theorem boundary_affine (k : ℤ) : boundary k 1 = candidateBoundary k := by
  simp only [boundary,qhom,one_pow,mul_one,pow_one]
  rw [candidate_content,primitive_eval]
  simp

theorem qhom_cast (u v : ℤ) :
    (qhom u v : ℤ) = ∑ i : Fin 16, primitiveCoefficients i*u^(2*i.val)*v^(30-2*i.val) := rfl

theorem qhom_mod_cast (u v : ℤ) :
    ((qhom u v : ℤ) : ZMod 11) = qhom (u:ZMod 11) (v:ZMod 11) := by simp [qhom]

/-- Complete projective residue certificate, including the direction v=0. -/
theorem projective_eleven (u v : ZMod 11) (h : u ≠ 0 ∨ v ≠ 0) : qhom u v ≠ 0 := by
  have cert : ∀ u v : ZMod 11, (u ≠ 0 ∨ v ≠ 0) → qhom u v ≠ 0 := by decide
  exact cert u v h

/-- Every primitive integral pair avoids the projective zero set modulo 11. -/
theorem primitive_pair_eleven {u v : ℤ} (huv : IsCoprime u v) : ¬(11:ℤ) ∣ qhom u v := by
  have hpair : (u:ZMod 11) ≠ 0 ∨ (v:ZMod 11) ≠ 0 := by
    by_contra h
    push_neg at h
    obtain ⟨a,b,hab⟩ := huv
    have hc := congrArg (fun z : ℤ => (z:ZMod 11)) hab
    push_cast at hc
    rw [h.1,h.2] at hc
    exact (by decide : (0:ZMod 11) ≠ 1) hc
  have hn := projective_eleven (u:ZMod 11) (v:ZMod 11) hpair
  intro hd
  apply hn
  rw [← qhom_mod_cast]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd

theorem primitive_pair_nonzero {u v : ℤ} (huv : IsCoprime u v) : qhom u v ≠ 0 := by
  intro h; exact primitive_pair_eleven huv (h ▸ dvd_zero 11)

/-- The exact eleven-adic order holds for every nonsingular rational parameter;
this is a polynomial theorem, not stable reduction at eleven. -/
theorem boundary_eleven_order {u v : ℤ} (huv : IsCoprime u v) (hv : v ≠ 0) :
    boundary u v ≠ 0 ∧ padicValInt 11 (boundary u v) = 6*padicValInt 11 v := by
  letI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hq := primitive_pair_nonzero huv
  have hpow := pow_ne_zero 6 hv
  have h100 : (100:ℤ) ≠ 0 := by norm_num
  have hn := mul_ne_zero (mul_ne_zero h100 hpow) hq
  refine ⟨hn, ?_⟩
  unfold boundary
  rw [padicValInt.mul (mul_ne_zero h100 hpow) hq,padicValInt.mul h100 hpow,
    padicValInt.eq_zero_of_not_dvd (by norm_num : ¬(11:ℤ) ∣ 100),
    padicValInt.eq_zero_of_not_dvd (primitive_pair_eleven huv)]
  simp only [zero_add,add_zero,padicValInt,Int.natAbs_pow]
  exact padicValNat.pow 6 (Int.natAbs_ne_zero.mpr hv)

end ArithCoh.Parshin.RationalBoundary
