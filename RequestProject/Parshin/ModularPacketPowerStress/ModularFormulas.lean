import RequestProject.Parshin.ModularPacketPowerStress.ModularIdentity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Modular
open ArithCoh.Parshin.IntrinsicDescent.Certificate Polynomial

theorem actual_mobius_U : U=Polynomial.C b*X-2 := by
  have h : poly Uc=poly [(-2:R),b] := polynomial_eq _ _ (by decide +kernel)
  change poly Uc=Polynomial.C b*X-2
  exact h.trans (by simp [poly,Polynomial.C_ofNat]; ring)

theorem actual_mobius_V : V=X+Polynomial.C b := by
  have h : poly Vc=poly [b,(1:R)] := polynomial_eq _ _ (by decide +kernel)
  simpa [V,poly,add_comm] using h

theorem actual_auxiliary_A : A= -6*(X^2-Polynomial.C a) := by
  have h := polynomial_eq Ac (scaleList (-6) (addList (powList [0,1] 2) [-a])) (by decide +kernel)
  convert h using 1 <;> simp [A,poly_scale,poly_add,poly_pow,poly,C_ofNat] <;> ring

theorem actual_auxiliary_B : B= -8*X*(X^2-Polynomial.C a) := by
  have h := polynomial_eq Bc (scaleList (-8) (mulList [0,1] (addList (powList [0,1] 2) [-a]))) (by decide +kernel)
  convert h using 1 <;> simp [B,poly_scale,poly_mul,poly_add,poly_pow,poly,C_ofNat] <;> ring

theorem actual_discriminant : disc= -13824*(X^2-Polynomial.C a)^2*(X^2+Polynomial.C a) := by
  rw [auxiliary_discriminant]
  have h := polynomial_eq
    [⟨0,-71663616⟩,⟨0,0⟩,⟨5971968,0⟩,⟨0,0⟩,⟨0,165888⟩,⟨0,0⟩,⟨-13824,0⟩]
    (scaleList (-13824) (mulList (powList (addList (powList [0,1] 2) [-a]) 2)
      (addList (powList [0,1] 2) [a]))) (by decide +kernel)
  convert h using 1 <;> simp [expectedDisc,poly_scale,poly_mul,poly_add,poly_pow,poly,C_ofNat] <;> ring
end ArithCoh.Parshin.ModularPacketPowerStress.Modular
