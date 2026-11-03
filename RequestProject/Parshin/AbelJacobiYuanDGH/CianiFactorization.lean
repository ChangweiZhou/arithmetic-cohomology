module
public import RequestProject.Parshin.AbelJacobiYuanDGH.Pairing
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.AbelJacobiYuanDGH
open scoped BigOperators

variable {J V L : Type*} [AddCommGroup J] [Module ℚ J]
  [AddCommGroup V] [Module ℚ V] [AddCommGroup L] [Module ℚ L]

/-- Rational homomorphism realization of the Klein-four deck/norm identity.
The full quotient having genus zero supplies the last input. -/
theorem ciani_norm_pullback_sum
    (pull : Fin 3 → V →ₗ[ℚ] J) (norm : Fin 3 → J →ₗ[ℚ] V)
    (deck : Fin 3 → J →ₗ[ℚ] J)
    (hPN : ∀ i z, pull i (norm i z) = z+deck i z)
    (hfull : ∀ z, ∑ i, deck i z = -z) :
    (∑ i, (pull i).comp (norm i)) = (2:ℚ) • LinearMap.id := by
  ext z
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, hPN,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, hfull, LinearMap.smul_apply, LinearMap.id_apply]
  simp only [← Nat.cast_smul_eq_nsmul ℚ]
  module

theorem rational_two_torsion_zero (x : L) (h : (2:ℚ) • x = 0) : x = 0 :=
  (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- On symmetric rigidified classes, the geometric zero-polarization theorem
must supply this torsion-kernel input. Rationalization then proves faithfulness. -/
theorem faithful_of_two_torsion_kernel {E : Type*} [AddCommGroup E] [Module ℚ E]
    (pol : L →ₗ[ℚ] E) (hk : ∀ x, pol x = 0 → (2:ℚ) • x = 0) :
    Function.Injective pol := by
  intro x y h
  have hz : pol (x-y) = 0 := by rw [map_sub, h, sub_self]
  exact sub_eq_zero.mp (rational_two_torsion_zero (x-y) (hk _ hz))

/-- (4.1): the output line-class equality is derived from the polarization
identity and the torsion kernel; it is not assumed as a structure field.
Theta is twice principal, so its polarization is 2*id and each quotient
pullback has polarization 2*P_i*N_i. -/
theorem ciani_theta_decomposition
    (pol : L →ₗ[ℚ] Module.End ℚ J) (Theta : L) (quotientTheta : Fin 3 → L)
    (pull : Fin 3 → V →ₗ[ℚ] J) (norm : Fin 3 → J →ₗ[ℚ] V)
    (hk : ∀ x, pol x = 0 → (2:ℚ) • x = 0)
    (hTheta : pol Theta = (2:ℚ) • LinearMap.id)
    (hquotient : ∀ i, pol (quotientTheta i) = (2:ℚ) • (pull i).comp (norm i))
    (hPN : (∑ i, (pull i).comp (norm i)) = (2:ℚ) • LinearMap.id) :
    (∑ i, quotientTheta i) = (2:ℚ) • Theta := by
  apply faithful_of_two_torsion_kernel pol hk
  simp only [map_sum, hquotient, ← Finset.smul_sum, map_smul, hTheta, hPN]

theorem ciani_pullback_factorization {B : Type*} [AddCommGroup B] [Module ℚ B]
    (f : L →ₗ[ℚ] B) (Theta : L) (quotientTheta : Fin 3 → L)
    (h : (∑ i, quotientTheta i) = (2:ℚ) • Theta) :
    (∑ i, f (quotientTheta i)) = (2:ℚ) • f Theta := by
  have hh := congrArg f h
  simpa only [map_sum, map_smul] using hh

theorem ciani_canonical_height (evaluate : L →ₗ[ℚ] ℝ)
    (Theta : L) (quotientTheta : Fin 3 → L)
    (h : (∑ i, quotientTheta i) = (2:ℚ) • Theta) :
    (∑ i, evaluate (quotientTheta i)) = 2*evaluate Theta := by
  simpa only [smul_eq_mul] using ciani_pullback_factorization evaluate Theta quotientTheta h

end ArithCoh.Parshin.AbelJacobiYuanDGH
