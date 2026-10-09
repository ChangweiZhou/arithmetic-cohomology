import RequestProject.Parshin.IterationTwentySeven.DyadicCompact
import RequestProject.Parshin.IterationTwentyOne.JacobianSupport

/-! Actual characteristic-zero Jacobian exclusion for every parameter in the
compact dyadic coset, including all extension-field projective points. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationTwentySeven
open IterationTwentyOne

theorem dyadic_discriminant_nonzero {u : ℤ_[2]} (hu : u∈dyadicParameterSet) :
    planeDiscriminantCandidate ((u:ℚ_[2])^2)≠0 := by
  have h := dyadic_bad_factors_nonzero hu
  have h1 : (u:ℚ_[2])^2-2≠0 := by
    simpa only [PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_mul,
      PadicInt.coe_natCast,PadicInt.coe_one,PadicInt.coe_pow] using (PadicInt.coe_ne_zero.mpr h.1)
  have h2 : (u:ℚ_[2])^2-1≠0 := by
    simpa only [PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_mul,
      PadicInt.coe_natCast,PadicInt.coe_one,PadicInt.coe_pow] using (PadicInt.coe_ne_zero.mpr h.2.1)
  have h3 : 3*(u:ℚ_[2])^2-2≠0 := by
    simpa only [PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_mul,
      PadicInt.coe_natCast,PadicInt.coe_one,PadicInt.coe_pow] using (PadicInt.coe_ne_zero.mpr h.2.2.1)
  have h4 : (u:ℚ_[2])^2+2≠0 := by
    simpa only [PadicInt.coe_sub,PadicInt.coe_add,PadicInt.coe_mul,
      PadicInt.coe_natCast,PadicInt.coe_one,PadicInt.coe_pow] using (PadicInt.coe_ne_zero.mpr h.2.2.2)
  unfold planeDiscriminantCandidate
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) (pow_ne_zero _ h1)) h2) (pow_ne_zero _ h3)) (pow_ne_zero _ h4)

/-- The excluded critical points range over any field extension of Q_2,
not merely Q_2-rational points. This is an algebraic Jacobian statement,
not a constructed stable model or moduli morphism. -/
theorem dyadic_geometric_jacobian {K : Type*} [Field K] [Algebra ℚ_[2] K]
    {u : ℤ_[2]} (hu : u∈dyadicParameterSet) {x y z : K}
    (hxyz : x≠0 ∨ y≠0 ∨ z≠0) :
    ¬(cianiDu ((algebraMap ℚ_[2] K (u:ℚ_[2]))^2) x y z=0 ∧
      cianiDv ((algebraMap ℚ_[2] K (u:ℚ_[2]))^2) x y z=0 ∧
      cianiDw ((algebraMap ℚ_[2] K (u:ℚ_[2]))^2) x y z=0) := by
  have h := (algebraMap ℚ_[2] K).injective.ne (dyadic_discriminant_nonzero hu)
  have hc : planeDiscriminantCandidate ((algebraMap ℚ_[2] K (u:ℚ_[2]))^2)≠0 := by
    simpa only [planeDiscriminantCandidate,map_mul,map_pow,map_sub,map_add,
      map_ofNat,map_zero,map_one] using h
  have h2 : (2:K)≠0 := by
    have hn : (algebraMap ℚ_[2] K) (2:ℚ_[2])≠(algebraMap ℚ_[2] K) 0 :=
      (algebraMap ℚ_[2] K).injective.ne (by norm_num)
    simpa only [map_ofNat,map_zero] using hn
  exact ciani_jacobian_exclusion h2 hxyz hc

end ArithCoh.Parshin.IterationTwentySeven
